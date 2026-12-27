import Noise.SmoothSigned

/-! The variance correction has size O(d β). The two frequency powers
from the signed measure cancel the inverse powers from the averaged slice. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {N : ℕ} {n : ℕ → ℕ} {b d : ℝ} {A : ℝ → ℝ}

def covariance (u : Fin N → ℝ) (d : ℝ) (H : ℝ → ℝ) :=
  ∑ I, maskWeight d I * ((q u I - d ^ 2) * Ex (fun x => H (lin (maskVec u I) x)))

theorem covariance_synth (u : Fin N → ℝ) (d : ℝ) (hb : 0 < b) (ha : Band b A) :
    covariance u d (synth A) =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), A t * signedCF u d t := by
  have hi (I : Cube N) : IntegrableOn (fun t => maskWeight d I * ((q u I - d ^ 2) *
      (A t * cf (maskVec u I) t))) (Set.Ioi 0) :=
    ((ha.test hb (f := cf (maskVec u I)) (by unfold cf; fun_prop)).const_mul _).const_mul _
  simp only [covariance, synth_ex ha, signedCF, mul_sum, mul_left_comm (A _) (maskWeight _ _),
    mul_left_comm (A _) (q _ _ - _), integral_finsetSum _ (fun I _ => hi I), integral_const_mul,
    mul_left_comm (q _ _ - _) (1 / π), mul_left_comm (maskWeight _ _) (1 / π)]

def envCov (t : ℝ) := exp (-(t ^ 2 / 16))

theorem envCov_pos (t : ℝ) : 0 < envCov t := exp_pos _

theorem envCov_int : Integrable envCov := by
  have h : envCov = fun t : ℝ => exp (-(1 / 16) * t ^ 2) := by
    funext t; unfold envCov; ring_nf
  rw [h]
  exact integrable_exp_neg_mul_sq (by norm_num)

theorem signed_majorant (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hd : d ^ 2 ≤ 1 / 4) (hm : 1 / 2 ≤ endMass u (2 * b))
    (ha : Band b A) {C : ℝ} (hc : 0 < C) (h : ∀ t, |t ^ 2 * A t| ≤ C) (t : ℝ) :
    |A t * signedCF u d t| ≤ C * d ^ 2 * (∑ i, u i ^ 4) * envCov (d * t) := by
  by_cases ht : 1 / 50 < b * |t|
  · rw [ha.support t ht, zero_mul, abs_zero]
    exact mul_nonneg (by positivity) (envCov_pos _).le
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (signed_bound u hu hd hm (le_of_not_gt ht))
    (abs_nonneg _)).trans ?_
  have hh := h t
  rw [abs_mul, abs_of_nonneg (sq_nonneg t)] at hh
  rw [envCov, mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg d))
      (sum_nonneg (s := univ) (f := fun i => u i ^ 4) fun _ _ => by positivity)) (exp_pos _).le)
  ring

theorem covariance_bound (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hb : 0 < b)
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 4) (hm : 1 / 2 ≤ endMass u (2 * b))
    (ha : Band b A) {C : ℝ} (hc : 0 < C) (h : ∀ t, |t ^ 2 * A t| ≤ C) :
    |covariance u d (synth A)| ≤
      (1 / π * C * ∫ t in Set.Ioi (0 : ℝ), envCov t) * d * (∑ i, u i ^ 4) := by
  have hi := ha.test hb (f := signedCF u d) (by unfold signedCF cf; fun_prop)
  have hj := ((envCov_int.comp_mul_left' hd.ne').integrableOn (s := Set.Ioi 0)).const_mul
    (C * d ^ 2 * ∑ i, u i ^ 4)
  rw [covariance_synth u d hb ha, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono hi.abs hj (signed_majorant u hu hd' hm ha hc h)))
    (by positivity : 0 ≤ 1 / π)).trans_eq ?_
  rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ hd, mul_zero, smul_eq_mul]
  field_simp

theorem covariance_eq (s : EndSeq n) (m : ℕ) :
    average (s.a m) (s.d m) (linearized s m) - sparseF s m =
      -(covariance (s.a m) (s.d m) (F (s.b m) (s.p m) 2) / (2 * s.p m)) := by
  unfold average sparseF sparseMean covariance
  rw [← sum_sub_distrib, sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun I _ => ?_
  simp only [linearized, Ex_sub, Ex_mul_left]
  ring

theorem covariance_comparison (hs : AveragedSpectrum) : CovarianceComparison := by
  intro n s
  obtain ⟨C, hc, h⟩ := hs.decay
  apply approx_beta s (1 / π * C * ∫ t in Set.Ioi (0 : ℝ), envCov t)
  filter_upwards [standard_range s] with m hm
  have hp : 1 / 2 ≤ s.p m := by unfold EndSeq.p; linarith [hm.1]
  have hp' : 0 < s.p m := by linarith
  have he := hs.band _ _ (s.b_pos m) hp' 2 (Or.inr rfl)
  have hf : F (s.b m) (s.p m) 2 = synth (avgSpec (s.b m) (s.p m) 2) :=
    funext (hs.two _ _ (s.b_pos m) hp')
  rw [covariance_eq, hf, abs_neg, abs_div, abs_of_pos (by positivity : 0 < 2 * s.p m)]
  exact (div_le_self (abs_nonneg _) (by linarith : 1 ≤ 2 * s.p m)).trans
    (covariance_bound (s.a m) (s.unit m) (s.b_pos m) (s.d_pos m) (by linarith [hm.1])
      (by linarith [hm.2]) he hc (h _ _ (s.b_pos m) hp 2 (Or.inr rfl)))

end
end Halfspace.Noise.Smoothing
