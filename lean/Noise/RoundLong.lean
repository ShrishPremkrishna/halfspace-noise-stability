import Noise.RoundSpec
import Half.Rounding

/-! The finite alternative away from a short even error vector.
Only the continuous squared deficit is used here. -/
namespace Halfspace.Noise.Round
open Real Finset

theorem long_cases (η : ℝ) (hη : 0 < η) : ∃ c > 0, ∀ (n : ℕ) (p : Fin 2) (w : Fin n → ℝ),
    (∀ i, |w i| ≤ 1 / 2) → (p = 0 → 1 / 2 < dot w w) →
    1 / 2 - Ex (fun x => sd p (lin w x) ^ 2) < c → CaseI η p w ∨ CaseII η p w := by
  set c := min 0.0003 (η ^ 2 / 100)
  have h2 : c ≤ 0.0003 := min_le_left _ _
  have h3 : c ≤ η ^ 2 / 100 := min_le_right _ _
  refine ⟨c, by positivity, fun n p w hw hne hΔ => ?_⟩
  have x0 := halfDist_nonneg w
  have near := halves_near hw
  -- the last step, common to both parities
  have fin : halfDist w ≤ η ^ 2 → Even #(bigs w) → 1 ≤ #(bigs w) → CaseI η p w ∨ CaseII η p w := fun hx he h1 => by
    have h2 : 2 ≤ #(bigs w) := by obtain ⟨r, hr⟩ := he; omega
    by_cases h4 : p = 0 ∧ #(bigs w) = 2
    · obtain ⟨u, hu, e⟩ := (isHalf_halves w).pair h4.2
      rw [e] at near
      exact Or.inl ⟨h4.1, u, 1 / 2, hu, by norm_num, by linarith, near.trans (by linarith [mul_pow η (1 / 2) 2])⟩
    · refine Or.inr ⟨bigs w, halves w, isHalf_halves w, he, h2, fun hp => ?_, near.trans (by nlinarith)⟩
      have : #(bigs w) ≠ 2 := fun h => h4 ⟨hp, h⟩
      obtain ⟨r, hr⟩ := he; omega
  fin_cases p
  · have hσ := hne rfl
    have h4 := (even_all w).trans_lt hΔ
    have h5 := (even_large w hw hσ.le).trans_lt h4
    have hx : 0.01 * halfDist w < c := by
      rcases min_lt_iff.1 h5 with h | h
      · norm_num at h h2; linarith
      · exact h
    have h6 := c1_le hw hσ.le
    have hx2 : halfDist w ≤ η ^ 2 := by norm_num at hx; linarith
    have hx3 : halfDist w ≤ 0.03 := by norm_num at hx h2 ⊢; linarith
    refine fin hx2 (even_bigs ?_) ?_
    · norm_num at h6 h2; linarith
    · by_contra h7
      have h8 : #(bigs w) = 0 := by omega
      have h9 := (isHalf_halves w).2
      have : halves w = 0 := by funext i; exact h9 i (by rw [card_eq_zero.1 h8]; simp)
      rw [this, sub_zero] at near
      norm_num at hx3; linarith
  · have h4 := (odd_all w).trans_lt hΔ
    have c1n := c1_nonneg hw
    have hm := c2_mul_le w
    have c2l : ∏ i, cos (2 * π * w i) ≤ 1 := by
      by_contra h5; push Not at h5
      nlinarith [sq_nonneg (halfDist w)]
    have h5 : 1 - ∏ i, cos (2 * π * w i) < 14 * c := by linarith
    have h6 : ∏ i, cos (π * w i) < 2 * c := by linarith
    norm_num at h2
    have hx : halfDist w ≤ 14 * c := by nlinarith [sq_nonneg (halfDist w)]
    refine fin (hx.trans (by linarith)) (even_bigs (by linarith)) ?_
    by_contra h7
    have h8 : bigs w = ∅ := card_eq_zero.1 (by omega)
    have h9 : (∏ i, cos (π * w i)) ^ 2 = ∏ i, (1 - sin (π * w i) ^ 2) := by
      rw [← prod_pow]; exact prod_congr rfl fun i _ => cos_sq' _
    have h10 := one_sub_sum_le (f := fun i => sin (π * w i) ^ 2) (fun i => sq_nonneg _) (fun i => sin_sq_le_one _) univ
    have h11 : ∑ i, sin (π * w i) ^ 2 = halfDist w := sum_congr rfl fun i _ => (min_small (by rw [h8]; simp)).symm
    rw [← h9, h11] at h10
    nlinarith

end Halfspace.Noise.Round
