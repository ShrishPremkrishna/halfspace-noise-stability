import Noise.CrossMoll
import Noise.CrossPair
import Half.QFun
import Half.Threshold

/-! The mollified bump of a form as an integral over a compact band of frequencies. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ}

theorem Ex_int {μ : Measure ℝ} (F : Cube n → ℝ → ℝ) (h : ∀ x, Integrable (F x) μ) :
    Ex (fun x => ∫ t, F x t ∂μ) = ∫ t, Ex (fun x => F x t) ∂μ := by
  simp only [Ex]
  rw [integral_div, integral_finsetSum _ fun x _ => h x]

theorem line_cos (s : ℝ) : ∫ t : ℝ, cos (t * s) * exp (-t ^ 2 / 2) = √(2 * π) * g0 s := by
  have h := integral_comp_abs (f := fun t : ℝ => cos (t * s) * exp (-t ^ 2 / 2))
  have e (t : ℝ) : cos (|t| * s) * exp (-|t| ^ 2 / 2) = cos (t * s) * exp (-t ^ 2 / 2) := by
    rw [sq_abs]
    rcases abs_choice t with h | h <;> rw [h]
    rw [neg_mul, cos_neg]
  simp only [e] at h
  rw [h, cos_gauss_int, show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num),
    sqrt_sq (by norm_num), g0]
  ring

theorem mol_rep (q : EndCut) (ε x : ℝ) : √(2 * π) * mol q ε x =
    ∫ z : ℝ, exp (-z ^ 2 / 2) * (kc q (ε * z) * cos (z * x) + ks q (ε * z) * sin (z * x)) := by
  have hk := q.k_cont
  have hF : Integrable (Function.uncurry fun y z : ℝ =>
      q.k y * (cos (z * (x - ε * y)) * exp (-z ^ 2 / 2))) (volume.prod volume) := by
    refine ((k_abs_int q).mul_prod gauss_integrable).mono' ?_ (.of_forall fun p => ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · simp only [Function.uncurry]
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      gcongr
      exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)
  rw [mol, ← integral_const_mul]
  have e1 (y : ℝ) : √(2 * π) * (q.k y * g0 (x - ε * y)) =
      ∫ z : ℝ, q.k y * (cos (z * (x - ε * y)) * exp (-z ^ 2 / 2)) := by
    rw [integral_const_mul, line_cos]; ring
  simp only [e1]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have i1 := (k_mul_int q (f := fun y => cos (ε * z * y)) (by fun_prop) fun _ => abs_cos_le_one _).mul_const
    (cos (z * x))
  have i2 := (k_mul_int q (f := fun y => sin (ε * z * y)) (by fun_prop) fun _ => abs_sin_le_one _).mul_const
    (sin (z * x))
  change ∫ y, q.k y * (cos (z * (x - ε * y)) * exp (-z ^ 2 / 2)) = _
  beta_reduce
  rw [kc, ks, ← integral_mul_const, ← integral_mul_const, ← integral_add i1 i2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change q.k y * (cos (z * (x - ε * y)) * exp (-z ^ 2 / 2)) = _
  rw [show z * (x - ε * y) = z * x - ε * z * y by ring, cos_sub]
  ring

theorem odd_mean (a u : Fin n → ℝ) (t : ℝ) : Ex (fun x => lin u x ^ 2 * sin (t * lin a x)) = 0 := by
  have h := Ex_equiv neg (fun x => lin u x ^ 2 * sin (t * lin a x))
  simp only [lin_neg, mul_neg, sin_neg, neg_sq, Ex_neg] at h
  linarith

theorem gram_rep (q : EndCut) (a u : Fin n → ℝ) {d : ℝ} (hd : 0 < d) (ε : ℝ) :
    √(2 * π) * Ex (fun x => lin u x ^ 2 * mol q ε (lin a x / d)) =
      d * ∫ t : ℝ, exp (-(d * t) ^ 2 / 2) * kc q (ε * (d * t)) * sqM a u t := by
  have hc := kc_cont q
  have hs := ks_cont q
  have i1 (x : Cube n) : Integrable fun z : ℝ => lin u x ^ 2 * (exp (-z ^ 2 / 2) *
      (kc q (ε * z) * cos (z * (lin a x / d)) + ks q (ε * z) * sin (z * (lin a x / d)))) := by
    refine Integrable.const_mul ?_ _
    refine (gauss_integrable.mul_const ((∫ y, |q.k y|) + ∫ y, |q.k y|)).mono'
      (by fun_prop) (.of_forall fun z => ?_)
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    gcongr
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (kc_bound q _)
    · exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (ks_bound q _)
  have e : √(2 * π) * Ex (fun x => lin u x ^ 2 * mol q ε (lin a x / d)) =
      ∫ z : ℝ, exp (-z ^ 2 / 2) * kc q (ε * z) * sqM a u (z / d) := by
    rw [← Ex_mul_left]
    simp only [mul_left_comm (√(2 * π)), mol_rep, ← integral_const_mul]
    rw [Ex_int _ i1]
    refine integral_congr_ae (.of_forall fun z => ?_)
    change Ex (fun x => lin u x ^ 2 * (exp (-z ^ 2 / 2) *
      (kc q (ε * z) * cos (z * (lin a x / d)) + ks q (ε * z) * sin (z * (lin a x / d))))) = _
    beta_reduce
    calc _ = Ex (fun x => exp (-z ^ 2 / 2) * kc q (ε * z) * (lin u x ^ 2 * cos (z / d * lin a x)) +
          exp (-z ^ 2 / 2) * ks q (ε * z) * (lin u x ^ 2 * sin (z / d * lin a x))) :=
          Ex_congr fun x => by
            rw [show z * (lin a x / d) = z / d * lin a x by ring]; ring
      _ = _ := by rw [Ex_add, Ex_mul_left, Ex_mul_left, odd_mean, mul_zero, add_zero, sqM]
  have c := Measure.integral_comp_mul_left (fun z : ℝ => exp (-z ^ 2 / 2) * kc q (ε * z) * sqM a u (z / d)) d
  simp only [mul_div_cancel_left₀ _ hd.ne'] at c
  rw [e, c, smul_eq_mul, abs_of_pos (inv_pos.mpr hd), mul_inv_cancel_left₀ hd.ne']

end
end Halfspace.Noise.Cross
