import Noise.SmoothEProduct
import Noise.SmoothESpectrum
import Noise.EndConcentration

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {n : ℕ → ℕ}

def dampE (z : ℝ) := exp (-(1/16:ℝ) * z ^ 2)
def boundE (z : ℝ) := dampE z * (z ^ 2 + z ^ 2 * (1 + z ^ 2)^2)
def boundJ (z : ℝ) := exp (-z ^ 2 / 2) * (1 + z ^ 2)

theorem boundE_pos (z : ℝ) : 0 ≤ boundE z := by unfold boundE dampE; positivity
theorem boundJ_pos (z : ℝ) : 0 ≤ boundJ z := by unfold boundJ; positivity

theorem boundE_int : IntegrableOn boundE (Set.Ioi 0) := by
  have i (r : ℕ) : IntegrableOn (fun z => z ^ r * dampE z) (Set.Ioi 0) := by
    unfold dampE
    rw [show (1/16:ℝ) = 1/8/2 by norm_num]
    exact gm_int (by norm_num) _
  refine (((i 2).const_mul 2).add ((i 4).const_mul 2) |>.add (i 6)).congr
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply, boundE]; ring

theorem boundJ_int : IntegrableOn boundJ (Set.Ioi 0) := by
  refine ((pow_gauss_integrable 0).add (pow_gauss_integrable 2)).congr_fun
    (fun z _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, boundJ]; ring

def jE (s : EndSeq n) (m : ℕ) (z : ℝ) :=
  exp (-z ^ 2 / 2) * endJ (s.a m) (s.d m) z / z ^ 2
def coeffE (s : EndSeq n) (m : ℕ) (z : ℝ) :=
  (z / s.d m)^2 * avgSpec (s.b m) (s.p m) 0 (z / s.d m)
def diffE (s : EndSeq n) (m : ℕ) (z : ℝ) :=
  (sparseCF (s.a m) (s.d m) z - exp (-z ^ 2 / 2)) / z^2
def rateE (s : EndSeq n) (m : ℕ) := s.β m / s.ell m + s.ell m
def remE (s : EndSeq n) (m : ℕ) (z : ℝ) :=
  (coeffE s m z * diffE s m z - 4*k0*jE s m z) / s.ell m

theorem rateE_zero (s : EndSeq n) : Tendsto (rateE s) atTop (𝓝 0) := by
  simpa using! s.beta_small.add s.ell_zero

theorem jE_bound (s : EndSeq n) (m : ℕ) {z : ℝ} (hz : 0 < z) :
    |jE s m z| ≤ s.ell m * boundJ z := by
  have h := endJ_nonneg (s.a m) (s.d m) z
  rw [jE, abs_of_nonneg (by positivity), boundJ]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (endJ_upper (s.a m) (s.d_pos m) z) (exp_pos _).le) (sq_nonneg z)).trans_eq ?_
  rw [EndSeq.ell]
  field_simp

theorem jE_int (s : EndSeq n) (m : ℕ) : IntegrableOn (jE s m) (Set.Ioi 0) := by
  refine (boundJ_int.const_mul (s.ell m)).mono' ?_ ?_
  · unfold jE endJ R4
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz using jE_bound s m hz

theorem bern_damp (s : EndSeq n) (m : ℕ) (hm : 1/2 ≤ endMass (s.a m) (2*s.b m))
    (z : ℝ) (hz : s.b m * |z / s.d m| ≤ 1/50) :
    exp (-(∑ i, bern (s.d m) z (s.a m i))) ≤ dampE z := by
  have hd := s.d_pos m
  have hh := end_sine_mass (s.a m) (u := z / s.d m) hm (by linarith)
  have he : ∑ i, sin (z/s.d m * s.a m i)^2 ≤
      2 * ∑ i, (1 - cos (z*s.a m i/s.d m)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [div_mul_eq_mul_div]
    nlinarith [sin_sq_add_cos_sq (z*s.a m i/s.d m), sq_nonneg (1-cos (z*s.a m i/s.d m))]
  have h := mul_le_mul_of_nonneg_left (hh.trans he) (sq_nonneg (s.d m))
  rw [show s.d m ^ 2 * ((z / s.d m) ^ 2 / 8) = z ^ 2 / 8 by field_simp] at h
  simp only [bern, ← mul_sum, dampE, exp_le_exp]
  linarith

theorem diffE_bound (s : EndSeq n) (m : ℕ) (hm : 1/2 ≤ endMass (s.a m) (2*s.b m))
    (hd : s.d m ^ 2 ≤ 1/4) {z : ℝ} (hz : 0 < z) (ht : s.b m * |z / s.d m| ≤ 1/50) :
    |diffE s m z - jE s m z| ≤ s.ell m * rateE s m * boundE z := by
  have hl := s.ell_pos m
  have hb : 0 ≤ s.β m := sum_nonneg fun _ _ => by positivity
  rw [diffE, jE, ← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hz)]
  have h1 := product_remainder (s.a m) (s.unit m) (s.d_pos m) hd z
  have h2 := bern_damp s m hm z ht
  refine (div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h2
    (by positivity))) (sq_nonneg z)).trans ?_
  change dampE z * (s.β m * z ^ 4 + (s.ell m * (z ^ 2 + z ^ 4)) ^ 2) / z ^ 2 ≤ _
  have he : s.ell m * rateE s m = s.β m + s.ell m ^ 2 := by
    rw [rateE]; field_simp
  rw [he, boundE, div_le_iff₀ (by positivity)]
  have h : 0 < dampE z := exp_pos _
  linarith only [show 0 ≤ dampE z * s.β m * z^4 * (1+z^2)^2 by positivity,
    show 0 ≤ dampE z * s.ell m ^ 2 * z ^ 4 by positivity]
end
end Halfspace.Noise.Smoothing
