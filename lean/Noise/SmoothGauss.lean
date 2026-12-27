import Noise.SmoothWing

/-! Gaussian cosine transforms at orders zero and two. -/

namespace Halfspace.Noise.Smoothing
open Real MeasureTheory
noncomputable section

theorem gauss_cf (t : ℝ) : Eg (fun x => cos (t * x)) = exp (-t ^ 2 / 2) := by
  have hk : k0 * √(π / 2) = 1 := by
    rw [k0, ← sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, sqrt_one]
  have h := even_integral (f := fun x => cos (x * t) * exp (-x ^ 2 / 2))
    (fun x => by rw [neg_mul, cos_neg, neg_sq])
  rw [cos_gauss_int] at h
  unfold Eg phi
  simp only [mul_comm t _, mul_left_comm (cos _) (k0 / 2), integral_const_mul, h]
  linear_combination exp (-t ^ 2 / 2) * hk

theorem gd2_mass : (∫ x, gd 2 x) = 0 := by
  have h : (∫ x, x ^ 2 * phi x) = 1 := Eg_pow_two
  simp only [gd_two, sub_mul, one_mul]
  rw [integral_sub (phi_pow_int 2) phi_int, h, phi_total, sub_self]

theorem gd0_cos (t : ℝ) :
    (∫ x, gd 0 x * cos (t * x)) = exp (-t ^ 2 / 2) := by
  simpa only [Eg, gd_zero, mul_comm (cos _) (phi _)] using gauss_cf t

theorem gd1_sin (t : ℝ) :
    (∫ x, gd 1 x * sin (t * x)) = -(t * exp (-t ^ 2 / 2)) := by
  have hi : Integrable (fun x => gd 0 x * (t * cos (t * x))) := by
    simp only [mul_left_comm (gd 0 _) t]
    exact (mul_cos_int (gd_int 0) t).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gd 0) (u' := gd 1) (v := fun x => sin (t * x)) (v' := fun x => t * cos (t * x))
    (fun x _ => gd_deriv 0 x) (fun x _ => by
      refine ((hasDerivAt_id' x).const_mul t).sin.congr_deriv ?_
      ring) hi (mul_sin_int (gd_int 1) t) (mul_sin_int (gd_int 0) t)
  simp only [mul_left_comm (gd 0 _) t, integral_const_mul, gd0_cos] at h
  linarith

theorem gd2_cos (t : ℝ) :
    (∫ x, gd 2 x * cos (t * x)) = -t ^ 2 * exp (-t ^ 2 / 2) := by
  have hi : Integrable (fun x => gd 1 x * (-t * sin (t * x))) := by
    simp only [mul_left_comm (gd 1 _) (-t)]
    exact (mul_sin_int (gd_int 1) t).const_mul _
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := gd 1) (u' := gd 2) (v := fun x => cos (t * x)) (v' := fun x => -t * sin (t * x))
    (fun x _ => gd_deriv 1 x) (fun x _ => by
      refine ((hasDerivAt_id' x).const_mul t).cos.congr_deriv ?_
      ring) hi (mul_cos_int (gd_int 2) t) (mul_cos_int (gd_int 1) t)
  simp only [mul_left_comm (gd 1 _) (-t), integral_const_mul, gd1_sin] at h
  linarith

end
end Halfspace.Noise.Smoothing
