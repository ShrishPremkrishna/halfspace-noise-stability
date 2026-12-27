import Noise.GaussConvolution

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

/-- Conditional density of the second coordinate given the first. -/
def gKernel (t x y : ℝ) := phi ((y - t * x) / √(1 - t ^ 2)) / √(1 - t ^ 2)

lemma sign_bound (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases Real.sign_apply_eq x with h|h|h <;> norm_num [h]

@[fun_prop] lemma sign_meas : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)

lemma sign_mean (s : ℝ) : Eg (fun x => Real.sign (x - s)) = -Q1 s := by
  have hi : Integrable (fun x => Real.sign (x - s) * phi x) := by
    refine Integrable.mono' phi_int (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    rw [norm_eq_abs, abs_mul, abs_of_pos (phi_pos _)]
    exact mul_le_of_le_one_left (phi_pos _).le (sign_bound _)
  have h1 : (∫ x in Iic s, Real.sign (x - s) * phi x) = -(∫ x in Iic s, phi x) := by
    rw [← integral_neg, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    exact setIntegral_congr_fun measurableSet_Iio fun x (hx : x < s) => by
      rw [Real.sign_of_neg (sub_neg.2 hx), neg_one_mul]
  have h2 : (∫ x in Ioi s, Real.sign (x - s) * phi x) = (∫ x in Ioi s, phi x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : s < x) => by
      rw [Real.sign_of_pos (sub_pos.2 hx), one_mul]
  rw [Eg, ← intervalIntegral.integral_Iic_add_Ioi (b := s) hi.integrableOn hi.integrableOn,
    h1, h2, Q1_primitive, ← intervalIntegral.integral_Ioi_sub_Ioi' phi_int.integrableOn
      phi_int.integrableOn, phi_half]
  have ht := intervalIntegral.integral_Iic_add_Ioi (b := s) phi_int.integrableOn phi_int.integrableOn
  rw [phi_total] at ht
  linarith

variable {t : ℝ}

lemma gKernel_pos (ht : t ^ 2 < 1) (x y : ℝ) : 0 < gKernel t x y :=
  div_pos (phi_pos _) (sqrt_pos.2 (sub_pos.2 ht))

lemma gKernel_symm (ht : t ^ 2 < 1) (x y : ℝ) :
    gKernel t x y * phi x = gKernel t y x * phi y := by
  unfold gKernel
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  apply phi_product
  rw [div_pow, div_pow, sq_sqrt (sub_nonneg.2 ht.le)]
  have h := sub_pos.2 ht
  field_simp
  ring

lemma gKernel_integral (ht : t ^ 2 < 1) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y : ℝ, f y * gKernel t x y) = Eg (fun z => f (√(1 - t ^ 2) * z + t * x)) := by
  have hd := sqrt_pos.2 (sub_pos.2 ht)
  have h := gauss_affine (fun y => f y * gKernel t x y) hd (t * x)
  have he (z : ℝ) : gKernel t x (√(1 - t ^ 2) * z + t * x) = phi z / √(1 - t ^ 2) := by
    rw [gKernel, add_sub_cancel_right, mul_div_cancel_left₀ _ hd.ne']
  simp only [he, ← mul_div_assoc, integral_div] at h
  exact (div_left_inj₀ hd.ne').mp h.symm

lemma gKernel_total (ht : t ^ 2 < 1) (x : ℝ) : (∫ y : ℝ, gKernel t x y) = 1 := by
  simpa only [one_mul, Eg_one] using gKernel_integral ht x (fun _ => 1)

lemma gKernel_sign (ht : t ^ 2 < 1) (x s : ℝ) :
    (∫ y : ℝ, Real.sign (y - s) * gKernel t x y) = H t s x := by
  rw [gKernel_integral ht x (fun y => Real.sign (y - s))]
  have hd := sqrt_pos.2 (sub_pos.2 ht)
  have he (z : ℝ) : Real.sign (√(1 - t ^ 2) * z + t * x - s) =
      Real.sign (z - -((t * x - s) / √(1 - t ^ 2))) := by
    rw [← sign_smul hd (z - _)]
    congr 1
    field_simp
    ring
  simp only [he, sign_mean, Q1_odd, neg_neg, H]

lemma gKernel_H (ht : t ^ 2 < 1) (x s : ℝ) :
    (∫ y : ℝ, H t s y * gKernel t x y) = H (t ^ 2) s x := by
  rw [gKernel_integral ht]
  have hd := sqrt_pos.2 (sub_pos.2 ht)
  have he (z : ℝ) : H t s (√(1 - t ^ 2) * z + t * x) =
      Q1 (t * z + (t ^ 2 * x - s) / √(1 - t ^ 2)) := by
    unfold H
    congr 1
    field_simp
    ring
  simp only [he, Q1_convolve]
  rw [H, div_div, ← sqrt_mul (sub_nonneg.2 ht.le),
    show (1 - t ^ 2) * (1 + t ^ 2) = 1 - (t ^ 2) ^ 2 by ring]

end
end Halfspace.Noise
