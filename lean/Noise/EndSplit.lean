import Noise.EndSpec

/-! Deterministic estimates for the truncated fourth moment. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {N : ℕ} {a : Fin N → ℝ} {d : ℝ}

theorem endLoss_pos (ha : ∑ i, a i ^ 2 = 1) (hd : 0 < d) : 0 < endLoss a d := by
  obtain ⟨i, hi, h⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  refine sum_pos' (fun _ _ => by positivity) ⟨i, hi, ?_⟩
  have : 0 < a i ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)
  positivity

theorem endLoss_le (ha : ∑ i, a i ^ 2 = 1) (d : ℝ) : endLoss a d ≤ 1 := by
  refine le_trans ?_ ha.le
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _) (min_le_left _ _)

theorem endLoss_fourth (hd : 0 < d) {h : ℝ} (ha : ∀ i, |a i| ≤ h) :
    ∑ i, a i ^ 4 ≤ (d ^ 2 + h ^ 2) * endLoss a d := by
  rw [endLoss, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases min_choice 1 (a i ^ 2 / d ^ 2) with e | e <;> rw [e]
  · have := sq_le_sq' (abs_le.mp (ha i)).1 (abs_le.mp (ha i)).2
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (a i)), sq_nonneg (a i * d)]
  · calc
      _ = d ^ 2 * (a i ^ 2 * (a i ^ 2 / d ^ 2)) := by field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)

/-- For every cutoff c > 0, each excluded square costs at most
(1 + d²/c²) times its contribution to the loss. -/
theorem endMass_lower (ha : ∑ i, a i ^ 2 = 1) (hd : 0 < d) {c : ℝ} (hc : 0 < c) :
    1 - d ^ 2 / c ^ 2 * endLoss a d - endLoss a d ≤ endMass a c := by
  suffices h : (∑ i, a i ^ 2) ≤ endMass a c + (1 + d ^ 2 / c ^ 2) * endLoss a d by
    rw [ha] at h
    linarith
  rw [endMass, sum_filter, endLoss, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact le_add_of_nonneg_right (by positivity)
  rw [zero_add]
  rcases min_choice 1 (a i ^ 2 / d ^ 2) with e | e <;> rw [e]
  · rw [mul_one]
    exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  have he : c ^ 2 ≤ a i ^ 2 := by
    rw [← sq_abs (a i)]
    exact pow_le_pow_left₀ hc.le (le_of_not_ge h) 2
  calc
    _ ≤ a i ^ 2 * (a i ^ 2 / c ^ 2) :=
      le_mul_of_one_le_right (sq_nonneg _) ((one_le_div (by positivity)).mpr he)
    _ = d ^ 2 / c ^ 2 * (a i ^ 2 * (a i ^ 2 / d ^ 2)) := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one

namespace EndSeq
variable {n : ℕ → ℕ} (s : EndSeq n)

theorem ell_le (m : ℕ) : s.ell m ≤ 1 := endLoss_le (s.unit m) _
theorem b_sq (m : ℕ) : s.b m ^ 2 = s.d m ^ 2 * s.ell m := by
  rw [b, mul_pow, sq_sqrt (s.ell_pos m).le]
theorem lightCut_pos (m : ℕ) : 0 < s.lightCut m :=
  mul_pos (s.d_pos m) (sqrt_pos.mpr (sqrt_pos.mpr (s.ell_pos m)))
theorem lightCut_sq (m : ℕ) : s.lightCut m ^ 2 = s.d m ^ 2 * √(s.ell m) := by
  rw [lightCut, mul_pow, sq_sqrt (sqrt_nonneg _)]
theorem lightCut_le (m : ℕ) : s.lightCut m ≤ s.d m :=
  mul_le_of_le_one_right (s.d_pos m).le (sqrt_le_one.mpr (sqrt_le_one.mpr (s.ell_le m)))

theorem beta_le (m : ℕ) : s.β m ≤ (s.d m ^ 2 + s.h m ^ 2) * s.ell m :=
  endLoss_fourth (s.d_pos m) (s.le m)

theorem beta_small : Tendsto (fun m => s.β m / s.ell m) atTop (𝓝 0) := by
  have h : Tendsto (fun m => s.d m ^ 2 + s.h m ^ 2) atTop (𝓝 0) := by
    simpa using (s.d_zero.pow 2).add (s.h_zero.pow 2)
  exact squeeze_zero (fun m => div_nonneg (sum_nonneg fun _ _ => by positivity)
    (s.ell_pos m).le) (fun m => (div_le_iff₀ (s.ell_pos m)).mpr (s.beta_le m)) h

theorem L_le (m : ℕ) : s.L m ≤ s.b m ^ 2 := by
  have hd := s.d_pos m
  rw [L, light, sum_filter, b_sq, ell, endLoss, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · have h1 := h.trans (s.lightCut_le m)
    have h2 : s.a m i ^ 2 ≤ s.d m ^ 2 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
    rw [min_eq_right ((div_le_one (by positivity)).mpr h2)]
    field_simp; exact le_rfl
  · positivity

theorem small_mass (m : ℕ) : 3 / 4 - s.ell m ≤ endMass (s.a m) (2 * s.b m) := by
  have hd := s.d_pos m
  have hl := s.ell_pos m
  refine le_trans ?_ (endMass_lower (s.unit m) hd (mul_pos (by norm_num) (s.b_pos m)))
  change _ ≤ 1 - _ * s.ell m - s.ell m
  rw [mul_pow, b_sq, show s.d m ^ 2 / (2 ^ 2 * (s.d m ^ 2 * s.ell m)) * s.ell m =
    1 / 4 by field_simp; ring]
  linarith

theorem light_mass (m : ℕ) :
    1 - √(s.ell m) - s.ell m ≤ endMass (s.a m) (s.lightCut m) := by
  have hd := s.d_pos m
  have hl := s.ell_pos m
  refine le_trans ?_ (endMass_lower (s.unit m) hd (s.lightCut_pos m))
  change _ ≤ 1 - _ * s.ell m - s.ell m
  rw [lightCut_sq, show s.d m ^ 2 / (s.d m ^ 2 * √(s.ell m)) * s.ell m = √(s.ell m) by
    field_simp; rw [sq_sqrt hl.le]]

theorem split_bounds : s.Split :=
  ⟨s.beta_le, s.beta_small, s.L_le, s.small_mass, s.light_mass⟩

end EndSeq
end
end Halfspace.Noise
