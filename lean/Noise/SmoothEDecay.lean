import Noise.SmoothEWave

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {a b : ℝ}

def gn (j : ℕ) := ∫ x, |gd j x|
def waveC (j : ℕ) := 2 * ((∫ x, |k x|) * gn (j+1)) + M * gn (j+1)

theorem waveC_nonneg (j : ℕ) : 0 ≤ waveC j := by
  have := M_pos
  unfold waveC gn
  positivity

theorem wave_peak_bound (b a t y : ℝ) (j : ℕ) {f : ℝ → ℝ}
    (_hc : Continuous f) (hf : ∀ x, |f x| ≤ 1) :
    |peak b a t y j f| ≤ (∫ x, |k x|) * gn (j+1) := by
  rw [peak, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (k_int.abs.mul_const _) ?_)
  filter_upwards with x
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hf _)).trans
    (mul_le_mul_of_nonneg_left (gd_bound j _) (abs_nonneg _))

theorem wave_bound (b a t y : ℝ) (j : ℕ) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |wave b a t y j f| ≤ M * gn j := by
  rw [wave, gn, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((gd_int j).abs.const_mul _) ?_)
  filter_upwards with x
  rw [abs_mul, abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hf _)).trans
    (mul_le_mul_of_nonneg_right (g_bound _) (abs_nonneg _))

theorem wave_sin (hb : 0 < b) (ha : 0 < a) (t y : ℝ) (j : ℕ) :
    t*a * wave b a t y j sin = 2 * peak b a t y j cos + wave b a t y (j+1) cos := by
  have h := wave_parts hb ha t y j (fun x => -cos x) sin
    (fun x => by simpa using! (hasDerivAt_cos x).neg) continuous_sin
    (fun x => by rw [abs_neg]; exact abs_cos_le_one _) abs_sin_le_one
  unfold peak wave at *
  simp only [mul_neg, integral_neg] at h
  linarith

theorem wave_sin_bound (hb : 0 < b) (ha : 0 < a) (t y : ℝ) (j : ℕ) :
    |t*a * wave b a t y j sin| ≤ waveC j := by
  rw [wave_sin hb ha, waveC]
  refine (abs_add_le _ _).trans (add_le_add ?_ (wave_bound _ _ _ _ _ abs_cos_le_one))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (wave_peak_bound _ _ _ _ _ continuous_cos abs_cos_le_one) zero_le_two

theorem wave_cos_bound (hb : 0 < b) (ha : 0 < a) (t y : ℝ) (j : ℕ) :
    |t*a * wave b a t y j cos| ≤ waveC j := by
  rw [wave_parts hb ha t y j sin cos hasDerivAt_sin continuous_cos abs_sin_le_one
    abs_cos_le_one, abs_neg, waveC]
  refine (abs_add_le _ _).trans (add_le_add ?_ (wave_bound _ _ _ _ _ abs_sin_le_one))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left (wave_peak_bound _ _ _ _ _ continuous_sin abs_sin_le_one) zero_le_two

theorem avg_wave (hb : 0 < b) (w t : ℝ) (j : ℕ) :
    √w * (t ^ 2 * avgSpec b w j t) =
    4 * ∫ y, k y * (t*√w * wave b (√w) t y j sin) := by
  let U (x y : ℝ) := k y * g (y + 2 * (√w*x) / b) * sin (t * (b*y + √w*x)) * gd j x
  have hu : Integrable (Function.uncurry U) (volume.prod volume) := by
    have h : Continuous (Function.uncurry U) := by unfold U Function.uncurry; fun_prop
    refine (((gd_int j).abs.const_mul M).mul_prod k_int.abs).mono' h.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Function.uncurry, U]
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_comm (M * _), ← mul_assoc |k z.2| M]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        (mul_le_mul_of_nonneg_left (g_bound _) (abs_nonneg _))) (abs_nonneg _)
  have he := integral_integral_swap hu
  have hl (x : ℝ) : -4 * (∫ y, U x y) = t * (spec b (√w*x) t * gd j x) := by
    rw [← mul_assoc t, spec_first hb]
    unfold U
    rw [integral_mul_const, mul_assoc]
  have hr (y : ℝ) : (∫ x, U x y) = k y * wave b (√w) t y j sin := by
    rw [wave, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold U
    ring
  have e := congrArg (fun r : ℝ => -4 * r) he
  rw [← integral_const_mul] at e
  simp only [hl, hr, integral_const_mul] at e
  rw [avgSpec]
  simp only [mul_left_comm (k _) (t * √w), integral_const_mul]
  linear_combination -(√w*t) * e

theorem avg_decay (hb : 0 < b) {w : ℝ} (hw : 1 / 2 ≤ w) (j : ℕ) (t : ℝ) :
    |t ^ 2 * avgSpec b w j t| ≤ 8 * ((∫ y, |k y|) * waveC j) := by
  have ha : 0 < √w := by rw [sqrt_pos]; linarith
  have hl : 1 / 2 ≤ √w := by nlinarith [sq_sqrt (show 0 ≤ w by linarith)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 1/2)
  refine (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans ?_
  rw [← abs_of_pos ha, ← abs_mul, avg_wave hb, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have h : |∫ y, k y * (t*√w * wave b (√w) t y j sin)| ≤ (∫ y, |k y|) * waveC j := by
    rw [← integral_mul_const]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (k_int.abs.mul_const _) ?_)
    filter_upwards with y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (wave_sin_bound hb ha _ _ _) (abs_nonneg _)
  linarith
end
end Halfspace.Noise.Smoothing
