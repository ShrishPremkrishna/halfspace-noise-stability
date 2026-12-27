import Noise.RoundSpectrum
import Noise.RoundBand

/-! Without a resonance, the cross term has zero limit in endpoint units. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory
open Smoothing (cosine cosine_cont cosine_le cosine_inverse mul_cos_int)
noncomputable section
variable (q : EndCut) {n : ℕ → ℕ} {s : EndSeq n}

def spec (q : EndCut) := cosine (weighted q)

lemma spec_cont : Continuous (spec q) := cosine_cont (weighted_int q)
lemma spec_zero : spec q 0 = 0 := by simp [spec,cosine,weighted,residual,q.moment]

lemma spec_decay : Decay (spec q) := by
  let A := ∫ x, |weighted q x|
  have hA : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  refine ⟨2 * A + 2, by positivity, fun x => ?_⟩
  have h : |spec q x| ≤ A := cosine_le (weighted_int q) x
  rcases le_total |x| 1 with hx|hx
  · have he : x^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
    nlinarith [mul_le_mul_of_nonneg_left he (abs_nonneg (spec q x))]
  · have he := congrArg abs (weighted_spectrum q (show 1 / 100 < |x| by linarith))
    rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    change x ^ 2 * |spec q x| = 2 at he
    linarith

lemma spec_int : Integrable (spec q) := (spec_decay q).int (spec_cont q)

def part {N : ℕ} (q : EndCut) (a : Fin N → ℝ) (b t : ℝ) := spec q (b*t) * psi a t

lemma part_int {N : ℕ} (a : Fin N → ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (part q a b) :=
  ((spec_int q).comp_mul_left' hb.ne').mul_bdd (c := 1)
    (psi_cont a).aestronglyMeasurable (Eventually.of_forall fun t => by
      rw [norm_eq_abs]; exact psi_abs_le_one a t)

lemma part_eq (s : EndSeq n) (m : ℕ) :
    Ex (fun x => s.res q m x * s.S m x) / s.b m ^ 2 =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), part q (s.a m) (s.b m) t := by
  let b := s.b m
  have hb := s.b_pos m
  have h (x : Cube (n m)) : s.res q m x * s.S m x / b ^ 2 =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), spec q (b*t) * cos (s.S m x * t) := by
    have he := cosine_inverse (weighted_even q) (weighted_cont q) (weighted_int q) (spec_int q)
      (s.S m x / b)
    change weighted q (s.S m x / b) = 1 / π * ∫ t in Set.Ioi (0 : ℝ),
      spec q t * cos (t * (s.S m x / b)) at he
    have hi := integral_comp_mul_left_Ioi' (fun t => spec q t * cos (t * (s.S m x / b))) 0 hb
    rw [mul_zero, smul_eq_mul] at hi
    rw [← hi] at he
    have h0 : Real.sign (s.S m x / b) = Real.sign (s.S m x) := by
      rw [div_eq_mul_inv, mul_comm, sign_smul (inv_pos.mpr hb)]
    rw [weighted, residual, h0] at he
    have h1 (t) : s.b m * t * (s.S m x / b) = s.S m x * t := by unfold b; field_simp
    simp only [h1] at he
    change (Real.sign (s.S m x) - q.g (s.S m x / b)) * s.S m x / b ^ 2 = _
    unfold b at *
    field_simp at he ⊢
    linarith
  have hi (x : Cube (n m)) :
      IntegrableOn (fun t => spec q (b*t) * cos (s.S m x * t)) (Set.Ioi 0) :=
    (((spec_int q).comp_mul_left' hb.ne').mul_bdd (c := 1)
      (continuous_cos.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [norm_eq_abs]; exact abs_cos_le_one _)).integrableOn
  have e := (integral_Ex_on _ hi).2
  simp only [Ex_mul_left, EndSeq.S, psi_eq] at e
  rw [← Ex_div, Ex_congr h, Ex_mul_left]
  exact congrArg ((1 / π) * ·) e.symm

lemma part_tail {N : ℕ} {a : Fin N → ℝ} {b : ℝ} (hb : 0 < b)
    (hm : 1 / 2 ≤ endMass a (2*b)) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, |spec q x| * (1+x^2) ≤ C) {M : ℝ} (hM : 0 < M) :
    |∫ t in Set.Ioi (M / b), part q a b t| ≤
      C * √(π / (1 / 2 / 2)) * (1 / M ^ 2 + 4 / M) := by
  have hT : 0 < M / b := by positivity
  have hg := div_sq_integrable_Ioi (exp_D_cont a (1/2)) (fun t => by
    rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith [sq_nonneg (D a t)]) hT
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
    (part_int q a hb).abs.integrableOn (hg.const_mul (C / b^2)) measurableSet_Ioi ?_).trans ?_)
  · intro t ht
    have ht' := hT.trans ht
    rw [part, abs_mul]
    have hx : |spec q (b*t)| ≤ C / b ^ 2 / t ^ 2 := by
      rw [div_div, ← mul_pow, le_div_iff₀ (by positivity)]
      linarith [h (b*t), abs_nonneg (spec q (b*t))]
    exact (mul_le_mul hx (psi_le a t) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (band_tail hb hm (by norm_num : (0 : ℝ) < 1/2) hT)
      (by positivity : 0 ≤ C / b^2)).trans_eq ?_
    field_simp; ring

lemma Nonresonant.part_small (hr : Nonresonant s) (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t ∈ Set.Ioc (0 : ℝ) (M / s.b m),
      |part q (s.a m) (s.b m) t| ≤ ε * exp (-(1/4) * D (s.a m) t ^ 2) := by
  obtain ⟨C,hC,h⟩ := spec_decay q
  obtain ⟨R,hR,hR'⟩ := exists_R (K := C) (by norm_num : (0 : ℝ) < 1/2) hε
  have he := (spec_cont q).tendsto 0
  rw [spec_zero] at he
  obtain ⟨δ,hδ,hδ'⟩ := Metric.tendsto_nhds_nhds.mp he ε hε
  have hb := (b_zero s).mul_const (2*R)
  rw [zero_mul] at hb
  filter_upwards [hr (2*M) R, small_bits s, hb.eventually (gt_mem_nhds hδ)] with m hd hm hb' t ht
  let x := s.b m * t
  have ht0 := ht.1
  have hbm := s.b_pos m
  have hx : 0 < x := mul_pos hbm ht0
  have hy : x ≤ M := by unfold x; rw [mul_comm]; exact (le_div_iff₀ hbm).mp ht.2
  have hbound : |spec q x| * exp (-(1/4) * D (s.a m) t ^ 2) ≤ ε := by
    by_cases h1 : R ≤ D (s.a m) t
    · have he' : |spec q x| ≤ C := by nlinarith [h x, mul_nonneg (abs_nonneg (spec q x)) (sq_nonneg x)]
      rw [mul_comm]
      refine (mul_le_mul (exp_le_exp.mpr ?_) he' (abs_nonneg _) (exp_pos _).le).trans hR'
      nlinarith
    have ht1 : 2 * s.b m * t ≤ 1 := by
      by_contra! h2
      exact h1 (hd t h2.le (by unfold x at hy; linarith)).le
    have hd' := small_distance hm (t := t) (by rwa [abs_of_pos ht0])
    have hx' : x < δ := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [le_abs_self t] : t ≤ 2*R) hbm.le) hb'
    have hs := hδ' (show dist x 0 < δ by rwa [dist_zero_right, norm_eq_abs, abs_of_pos hx])
    rw [dist_zero_right, norm_eq_abs] at hs
    exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (D (s.a m) t)]))).trans hs.le
  rw [part, abs_mul]
  refine (mul_le_mul_of_nonneg_left (psi_le _ _) (abs_nonneg _)).trans ?_
  rw [show -(1/2 : ℝ) * D (s.a m) t ^ 2 =
    -(1/4) * D (s.a m) t ^ 2 + -(1/4) * D (s.a m) t ^ 2 by ring, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hbound (exp_pos _).le

end
end Halfspace.Noise.Round
