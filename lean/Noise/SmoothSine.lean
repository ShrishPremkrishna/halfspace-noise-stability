import Noise.SmoothMoments

/-! The compact sine integral and its primitive. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
noncomputable section

theorem ψ_int : IntegrableOn ψ (Set.Ioi 0) := by
  have h : Integrable bump := bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport
  unfold ψ
  simpa only [div_eq_mul_inv] using
    (integrableOn_Ioi_comp_mul_right_iff bump 0
      (show 0 < (2 * π)⁻¹ by positivity)).2 h.integrableOn

theorem k_angular (x : ℝ) :
    2 * k x = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ψ t * cos (t * x) := by
  have h := integral_comp_mul_left_Ioi' (fun t => ψ t * cos (t * x)) 0
    (show 0 < 2 * π by positivity)
  rw [mul_zero, smul_eq_mul] at h
  rw [← h, k_cos]
  simp only [ψ, mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0)]
  rw [← mul_assoc, ← mul_assoc, show 2 / π * (2 * π) = 2 * 2 by field_simp]

def g (x : ℝ) := 2 / π * ∫ t in Set.Ioi (0 : ℝ), ψ t * sin (t * x) / t

theorem odd (x : ℝ) : g (-x) = -g x := by
  simp [g, neg_div, integral_neg]

theorem g_zero : g 0 = 0 := by simp [g]

theorem sine (b : ℝ) (hb : 0 < b) (x : ℝ) :
    g (x / b) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ψ (b * t) * sin (t * x) / t := by
  have h := integral_comp_mul_left_Ioi' (fun t => ψ t * sin (t * (x / b)) / t) 0 hb
  rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h
  rw [g, ← h]
  apply congrArg (fun a : ℝ => 2 / π * a)
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [show b * t * (x / b) = t * x by field_simp]
  field_simp

theorem sine_int (x : ℝ) :
    IntegrableOn (fun t => ψ t * sin (t * x) / t) (Set.Ioi 0) := by
  refine (ψ_int.norm.mul_const |x|).mono' ?_ ?_
  · exact (ψ_cont.measurable.mul (measurable_id.mul_const x).sin |>.div
      measurable_id).aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t)
  simp only [norm_eq_abs, abs_div, abs_mul]
  calc
    _ ≤ |ψ t| * |t * x| / |t| := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by rw [abs_mul, abs_of_pos ht]; field_simp

theorem g_deriv (x : ℝ) : HasDerivAt g (2 * k x) x := by
  rw [k_angular]
  refine HasDerivAt.const_mul _ ?_
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => ψ t * sin (t * y) / t) (F' := fun y t => ψ t * cos (t * y))
    (x₀ := x) (s := Set.univ) univ_mem
    (Eventually.of_forall fun y => (sine_int y).aestronglyMeasurable)
    (sine_int x) (ψ_cont.mul (continuous_cos.comp (continuous_id.mul_const x))).aestronglyMeasurable
    ?_ ψ_int.norm ?_).2
  · exact Eventually.of_forall fun t y _ => by
      rw [norm_mul, norm_eq_abs (cos _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t (ht : 0 < t) y _
  refine (((((hasDerivAt_id' y).const_mul t).sin).const_mul (ψ t)).div_const t).congr_deriv ?_
  field_simp

theorem lip : ∃ C : ℝ, 0 < C ∧ Lip g C := by
  obtain ⟨C, hc, h⟩ := k_tail 0
  refine ⟨C, hc, fun x y => ?_⟩
  have a : ∀ t, ‖2 * k t‖ ≤ C := fun t => by
    rw [norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [show |k t| * (1 + 1) ≤ C by simpa only [pow_zero] using h t]
  exact (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (g_deriv t).hasDerivWithinAt) (fun t _ => a t)
    (Set.mem_univ y) (Set.mem_univ x)

theorem g_primitive (x : ℝ) : g x = 2 * ∫ t in (0 : ℝ)..x, k t := by
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => g_deriv t)
      ((continuous_const.mul k_cont).intervalIntegrable _ _), g_zero, sub_zero]

theorem g_tail_eq (x : ℝ) : 1 - g x = 2 * ∫ t in Set.Ioi x, k t := by
  have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x)
    k_int.integrableOn k_int.integrableOn
  rw [g_primitive]
  linarith [k_mass, even_integral k_even]

end
end Halfspace.Noise.Smoothing
