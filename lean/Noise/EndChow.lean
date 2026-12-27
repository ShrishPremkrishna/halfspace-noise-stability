import Noise.Rotate
import Noise.EndSpec

/-! Uniform affine Chow estimate by differentiating the radial Gaussian moment. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section

def radialSlope (s : ℝ) := k0 * exp (-s ^ 2 / 2)

theorem radialSlope_bounds (s : ℝ) : 0 < radialSlope s ∧ radialSlope s ≤ 1 := by
  unfold radialSlope
  exact ⟨mul_pos k0_pos (exp_pos _), (mul_le_of_le_one_left (exp_pos _).le k0_bounds.2).trans
    (exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))⟩

theorem radialSlope_deriv (s : ℝ) :
    HasDerivAt radialSlope (-(s * radialSlope s)) s := by
  unfold radialSlope
  exact ((gauss_deriv' s).const_mul k0).congr_deriv (by ring)

theorem radialSlope_sq (s : ℝ) : s ^ 2 * radialSlope s ≤ 2 := by
  have h : s ^ 2 * k0 ≤ s ^ 2 := mul_le_of_le_one_right (sq_nonneg _) k0_bounds.2
  rw [radialSlope, ← mul_assoc, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp (s ^ 2 / 2)]

theorem radial_taylor (s u : ℝ) (hu : 1 / 2 ≤ u) :
    u * Q (s / u) ≤ Q s + radialSlope s * (u - 1) + 4 * (u - 1) ^ 2 := by
  let w (t : ℝ) := 1 + t * (u - 1)
  have hw (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 1 / 2 ≤ w t := by
    unfold w
    nlinarith [ht.1, ht.2]
  let F (t : ℝ) := w t * Q (s / w t)
  let A (t : ℝ) := (u - 1) * radialSlope (s / w t)
  let B (t : ℝ) := (u - 1) ^ 2 * ((s / w t) ^ 2 * radialSlope (s / w t)) / w t
  have dw (t : ℝ) : HasDerivAt w (u - 1) t := by
    simpa [w] using (((hasDerivAt_id' t).mul_const (u - 1)).const_add 1)
  have df (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt F (A t) t := by
    have h : 0 < w t := by linarith [hw t ht]
    have e := (hasDerivAt_const t s).div (dw t) h.ne'
    refine ((dw t).mul ((Q_deriv _).comp t e)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.div_apply, A, Q_split, radialSlope]
    field_simp; ring
  have da (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt A (B t) t := by
    have h : 0 < w t := by linarith [hw t ht]
    have e := (hasDerivAt_const t s).div (dw t) h.ne'
    refine (((radialSlope_deriv _).comp t e).const_mul (u - 1)).congr_deriv ?_
    simp only [Pi.div_apply, B]
    field_simp; ring
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope F A zero_lt_one
    (fun x hx => (df x hx).continuousAt.continuousWithinAt)
    (fun x hx => df x (Set.Ioo_subset_Icc_self hx))
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right ht.2.le
  obtain ⟨v, hv, he'⟩ := exists_hasDerivAt_eq_slope A B ht.1
    (fun x hx => (da x (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => da x (hsub (Set.Ioo_subset_Icc_self hx)))
  have hl := hw v (hsub (Set.Ioo_subset_Icc_self hv))
  have hb : B v ≤ 4 * (u - 1) ^ 2 := by
    unfold B; rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left (radialSlope_sq (s / w v)) (sq_nonneg (u-1)),
      mul_le_mul_of_nonneg_left hl (sq_nonneg (u-1))]
  rw [he', sub_zero, div_le_iff₀ ht.1] at hb
  have h0 : w 0 = 1 := by simp [w]
  have h1 : w 1 = u := by simp [w]
  simp only [F, h0, h1, div_one, one_mul, sub_zero] at he
  rw [he] at hb
  simp only [A, h0, div_one] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left ht.2.le (sq_nonneg (u-1))]

end
end Halfspace.Noise
