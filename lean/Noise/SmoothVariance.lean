import Noise.SmoothBand
import Noise.SmoothGauss

/-! The Gaussian and its variance derivative as multipliers on the slice. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
noncomputable section
attribute [local fun_prop] g_cont

variable {b w : ℝ}

theorem F_int (b w : ℝ) (j : ℕ) (v : ℝ) :
    Integrable (fun x => pair b (√w * x) v * gd j x) :=
  int_mul_gd (by unfold pair; fun_prop) (fun _ => pair_bound _ _ _) _

theorem F_bound (b w : ℝ) (j : ℕ) (v : ℝ) :
    |F b w j v| ≤ M ^ 2 * ∫ x, |gd j x| := by
  rw [← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (F_int b w j v).abs ((gd_int j).abs.const_mul _) fun x => ?_)
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (pair_bound _ _ _) (abs_nonneg _)

theorem synth_gauss {a : ℝ → ℝ} (ha : Band b a) (u : ℝ) (j : ℕ) :
    (∫ x, synth a (u * x) * gd j x) =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), a t * cosine (gd j) (t * u) := by
  let L (x t : ℝ) := a t * cos (t * (u * x)) * gd j x
  have hi : Integrable (Function.uncurry L)
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    refine ((gd_int j).abs.mul_prod ha.int.abs.integrableOn).mono' ?_ ?_
    · have := ha.cont
      unfold Function.uncurry L
      exact Continuous.aestronglyMeasurable (by fun_prop)
    refine Eventually.of_forall fun z => ?_
    change ‖a z.2 * cos (z.2 * (u * z.1)) * gd j z.1‖ ≤ |gd j z.1| * |a z.2|
    rw [norm_eq_abs, abs_mul, abs_mul, mul_comm _ |gd j z.1|]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (abs_cos_le_one _)) (abs_nonneg _)
  have e (t : ℝ) : (∫ x, L x t) = a t * cosine (gd j) (t * u) := by
    simp only [L, ← mul_assoc t u, mul_assoc (a t), mul_comm (cos _) (gd j _),
      integral_const_mul, cosine]
  have h := integral_integral_swap hi
  simp only [e] at h
  simp only [L, integral_mul_const] at h
  simp only [synth, mul_assoc (1 / π), integral_const_mul, h]

theorem F_formula (hb : 0 < b) (w : ℝ) (j : ℕ) (v : ℝ) :
    F b w j v = (∫ x, gd j x) +
      1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * cosine (gd j) (t * √w) := by
  have e (x : ℝ) : synth (spec b v) (√w * x) = pair b (√w * x) v - 1 := by
    rw [slice_bounds.inversion _ hb]; ring
  have h := synth_gauss (spec_band hb v) √w j
  simp only [e, sub_mul, one_mul, integral_sub (F_int b w j v) (gd_int j)] at h
  unfold F
  linarith

theorem cf0 (hw : 0 < w) (t : ℝ) : cosine (gd 0) (t * √w) = gaussCF w t := by
  rw [cosine, gd0_cos, mul_pow, sq_sqrt hw.le, mul_comm (t ^ 2), gaussCF]

theorem cf2 (hw : 0 < w) (t : ℝ) :
    cosine (gd 2) (t * √w) = -(w * t ^ 2) * gaussCF w t := by
  rw [cosine, gd2_cos, mul_pow, sq_sqrt hw.le, mul_comm (t ^ 2), gaussCF]

theorem variance_formulas : VarianceFormulas := by
  refine ⟨fun b w hb hw v => ?_, fun b w hb hw v => ?_, ?_⟩
  · simp only [F_formula hb, cf0 hw, gd_zero, phi_total]
  · simp only [F_formula hb, cf2 hw, gd2_mass, zero_add]
  · let A (j : ℕ) := M ^ 2 * ∫ x, |gd j x|
    have h (j : ℕ) : 0 ≤ A j := (abs_nonneg _).trans (F_bound 1 1 j 0)
    exact ⟨A 0 + A 2 + 1, by linarith [h 0, h 2], fun b w v =>
      (add_le_add (F_bound b w 0 v) (F_bound b w 2 v)).trans
        (le_add_of_nonneg_right zero_le_one)⟩

end
end Halfspace.Noise.Smoothing
