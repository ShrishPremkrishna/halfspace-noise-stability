import Noise.SmoothSlice

/-! A first integration by parts, keeping one kernel factor outside the
remaining sine representation. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
noncomputable section

variable {b : ℝ}

theorem mul_sin_int {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => f x * sin (t * x)) μ :=
  hf.mul_bdd (continuous_sin.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_sin_le_one _)

theorem mul_cos_int {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => f x * cos (t * x)) μ :=
  hf.mul_bdd (continuous_cos.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
    (Eventually.of_forall fun _ => abs_cos_le_one _)

def wing (b v u : ℝ) := (2 / b * k ((u - v) / b)) * g ((u + v) / b)

theorem wing_int (hb : 0 < b) (v : ℝ) : Integrable (wing b v) := by
  have h : Integrable (fun u => 2 / b * k ((u - v) / b)) := by
    simpa only [sub_eq_add_neg] using (shift_int k_int hb (-v)).const_mul (2 / b)
  exact h.mul_bdd (g_cont.comp
    ((continuous_id'.add_const v).div_const _)).aestronglyMeasurable
      (Eventually.of_forall fun _ => g_bound _)

theorem wing_neg (b v x : ℝ) : wing b (-v) (-x) = -wing b v x := by
  rw [wing, wing, show -x - -v = -(x - v) by ring, show -x + -v = -(x + v) by ring,
    neg_div, neg_div, k_even, odd, mul_neg]

theorem slice_deriv (b v u : ℝ) :
    HasDerivAt (slice b v) (wing b (-v) u + wing b v u) u := by
  have h₁ := (g_deriv _).comp u (((hasDerivAt_id' u).add_const v).div_const b)
  have h₂ := (g_deriv _).comp u (((hasDerivAt_id' u).sub_const v).div_const b)
  refine ((h₁.mul h₂).sub_const 1).congr_deriv ?_
  simp only [Function.comp_apply, wing, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem wing_reflect (b v t : ℝ) :
    (∫ u, wing b (-v) u * sin (t * u)) = ∫ u, wing b v u * sin (t * u) := by
  rw [← integral_neg_eq_self (fun u => wing b (-v) u * sin (t * u))]
  simp only [wing_neg, mul_neg, sin_neg, neg_mul, neg_neg]

theorem spec_parts (hb : 0 < b) (v t : ℝ) :
    t * spec b v t = -2 * ∫ u, wing b v u * sin (t * u) := by
  have hi := slice_int hb v
  have h₁ := mul_sin_int (wing_int hb (-v)) t
  have h₂ := mul_sin_int (wing_int hb v) t
  have h₃ : Integrable (fun u => slice b v u * (t * cos (t * u))) := by
    simp only [mul_left_comm (slice b v _) t]
    exact (mul_cos_int hi t).const_mul t
  have h₄ : Integrable (fun u => (wing b (-v) u + wing b v u) * sin (t * u)) := by
    simp only [add_mul]
    exact h₁.add h₂
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := slice b v) (u' := fun u => wing b (-v) u + wing b v u)
    (v := fun u => sin (t * u)) (v' := fun u => t * cos (t * u))
    (fun u _ => slice_deriv b v u) (fun u _ => by
      refine ((hasDerivAt_id' u).const_mul t).sin.congr_deriv ?_
      ring) h₃ h₄ (mul_sin_int hi t)
  simp only [mul_left_comm (slice b v _) t, integral_const_mul, add_mul,
    integral_add h₁ h₂, wing_reflect] at e
  unfold spec cosine
  linarith

theorem spec_first (hb : 0 < b) (v t : ℝ) :
    t * spec b v t =
      -4 * ∫ y, k y * g (y + 2 * v / b) * sin (t * (b * y + v)) := by
  rw [spec_parts hb]
  have e := gauss_affine (fun u => wing b v u * sin (t * u)) hb v
  have h (y : ℝ) : wing b v (b * y + v) = 2 / b * (k y * g (y + 2 * v / b)) := by
    rw [wing, add_sub_cancel_right, mul_div_cancel_left₀ _ hb.ne',
      show (b * y + v + v) / b = y + 2 * v / b by field_simp; ring, mul_assoc]
  simp only [h, mul_assoc (2 / b), integral_const_mul] at e
  rw [← div_mul_cancel₀ (∫ u, wing b v u * sin (t * u)) hb.ne', ← e]
  simp only [mul_assoc (k _)]
  field_simp
  ring

end
end Halfspace.Noise.Smoothing
