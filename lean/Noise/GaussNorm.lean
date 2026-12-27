import Noise.GaussKernel

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

variable {t : ℝ}

@[fun_prop] lemma gKernel_cont (t : ℝ) : Continuous (fun z : ℝ × ℝ => gKernel t z.1 z.2) := by
  unfold gKernel
  fun_prop

lemma gKernel_joint_int (ht : t ^ 2 < 1) :
    Integrable (fun z : ℝ × ℝ => gKernel t z.1 z.2 * phi z.1) (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × ℝ => gKernel t z.1 z.2 * phi z.1) :=
    (gKernel_cont t).mul (phi_cont.comp continuous_fst)
  refine (integrable_prod_iff hc.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards with x
    have h : Integrable (gKernel t x) := Integrable.of_integral_ne_zero
      (show (∫ y : ℝ, gKernel t x y) ≠ 0 by rw [gKernel_total ht]; norm_num)
    exact h.mul_const (phi x)
  · have he (x : ℝ) : (∫ y : ℝ, ‖gKernel t x y * phi x‖) = phi x := by
      simp only [norm_eq_abs, abs_of_pos (mul_pos (gKernel_pos ht _ _) (phi_pos _)),
        integral_mul_const, gKernel_total ht, one_mul]
    change Integrable (fun x => ∫ y : ℝ, ‖gKernel t x y * phi x‖) volume
    simp only [he]
    exact phi_int

/-- Reversibility of the Gaussian kernel gives equality at every threshold. -/
lemma norm_eq_sign (ht : t ^ 2 < 1) (s : ℝ) : normCurve t s = signCurve (t ^ 2) s := by
  let F := fun x y => (H t s x * Real.sign (y - s)) * (gKernel t x y * phi x)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hc : Measurable (Function.uncurry F) := by
      unfold F Function.uncurry gKernel
      fun_prop
    refine Integrable.mono' (gKernel_joint_int ht) hc.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖H t s z.1 * Real.sign (z.2 - s) * (gKernel t z.1 z.2 * phi z.1)‖ ≤ _
    rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (gKernel_pos ht _ _) (phi_pos _)), abs_mul]
    exact mul_le_of_le_one_left (mul_pos (gKernel_pos ht _ _) (phi_pos _)).le
      ((mul_le_of_le_one_left (abs_nonneg _) (H_bound _ _ _)).trans (sign_bound _))
  have left (x : ℝ) : (∫ y : ℝ, F x y) = H t s x ^ 2 * phi x := by
    have he (y : ℝ) : F x y = H t s x * (Real.sign (y - s) * gKernel t x y) * phi x := by
      unfold F; ring
    simp only [he, integral_mul_const, integral_const_mul, gKernel_sign ht, sq]
  have right (y : ℝ) : (∫ x : ℝ, F x y) = Real.sign (y - s) * H (t ^ 2) s y * phi y := by
    have he (x : ℝ) : F x y = Real.sign (y - s) * (H t s x * gKernel t y x) * phi y := by
      unfold F
      rw [gKernel_symm ht]
      ring
    simp only [he, integral_mul_const, integral_const_mul, gKernel_H ht]
  simpa only [left, right, normCurve, signCurve, Eg] using integral_integral_swap hi

theorem gauss_norm : GaussNorm := by
  intro t ht ht'
  have ht2 : t ^ 2 < 1 := by nlinarith
  rw [norm_eq_sign ht2, sign_arcsin _ (sq_nonneg _) ht2]

end
end Halfspace.Noise
