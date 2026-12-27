import Noise.Rotate

/-! Control first the perpendicular part, then the length and the direction. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

theorem chow_perp (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    W a - dot a (chow a) ^ 2 ≤ 265 ^ 2 * mass4 a := by
  let p := chow a - dot a (chow a) • a
  have hd : dot a a = 1 := (dot_self_eq a).trans ha
  have ho : dot a p = 0 := by unfold p; rw [dot_sub_right, dot_smul_right, hd]; ring
  have he : dot p p = W a - dot a (chow a) ^ 2 := by
    unfold p
    rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_right,
      dot_comm (chow a) a, hd, chow_sq]
    ring
  rw [← he]
  have hb := mass4_pos a ha
  by_cases hp : p = 0
  · rw [hp, dot_zero_left]; positivity
  have hv : dot a (hat p) = 0 := by rw [hat, dot_smul_right, ho, mul_zero]
  have hu := perturb_upper a (hat p) ha (hat_self hp) hv
  have he' : dot (hat p) (chow a) = √(dot p p) := by
    have h : dot p (chow a) = dot p p := by
      conv_rhs => rhs; unfold p
      rw [dot_sub_right, dot_smul_right, dot_comm p a, ho]
      ring
    rw [hat_dot, h]
    have hs := hat_pos hp
    nth_rw 2 [← mul_self_sqrt (dot_self_nonneg p)]
    field_simp
  rw [dot_add_left, dot_smul_left, he'] at hu
  have hl : √(dot p p) ≤ 265 * √(mass4 a) := by
    apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hb)
    linarith [(abs_le.mp (chow_mean a ha)).1, sq_sqrt hb.le]
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) hl 2
  rwa [sq_sqrt (dot_self_nonneg p), mul_pow, sq_sqrt hb.le] at hs

theorem chow_dist_sq (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    dot (chow a - k0 • a) (chow a - k0 • a) ≤ 71000 * mass4 a := by
  have hd : dot a a = 1 := (dot_self_eq a).trans ha
  have h := pow_le_pow_left₀ (abs_nonneg _) (chow_mean a ha) 2
  rw [sq_abs] at h
  have h1 : mass4 a ≤ 1 := by simpa only [hd, one_pow] using mass4_le_dot_sq a
  rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_right, dot_comm (chow a) a, hd, chow_sq]
  nlinarith [mass4_nonneg a, chow_perp a ha]

theorem W_nonneg (a : Fin n → ℝ) : 0 ≤ W a := by rw [← chow_sq]; exact dot_self_nonneg _

theorem mean_le_sqrt_W (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    dot a (chow a) ≤ √(W a) := by
  have h := abs_dot_le a (chow a)
  rw [chow_sq, dot_self_eq, ha, sqrt_one, one_mul] at h
  exact (le_abs_self _).trans h

/-- The length estimate does not need a smallness hypothesis. -/
theorem sqrt_W_close (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    |√(W a) - k0| ≤ 72000 * mass4 a := by
  have h := chow_dist_sq a ha
  have hd : dot a a = 1 := (dot_self_eq a).trans ha
  rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_right,
    dot_comm (chow a) a, hd, chow_sq] at h
  have h0 := mass4_nonneg a
  obtain ⟨hl, hu⟩ := abs_le.mp (chow_mean a ha)
  apply abs_le.mpr
  constructor
  · linarith [mean_le_sqrt_W a ha]
  · have hw := sq_sqrt (W_nonneg a)
    have hsq := sq_nonneg (√(W a) - k0)
    apply le_of_mul_le_mul_left _ (show 0 < 2 * k0 by have := k0_pos; positivity)
    nlinarith [mul_le_mul_of_nonneg_left hu k0_pos.le,
      mul_le_mul_of_nonneg_right k0_bounds.1 h0]

theorem sqrt_W_lower (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (h : mass4 a ≤ 1/32) :
    1/4 ≤ √(W a) := by
  linarith [mean_le_sqrt_W a ha, (abs_le.mp (chow_mean a ha)).1, k0_bounds.1]

theorem chow_ne (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) : chow a ≠ 0 := by
  intro h
  have he := chow_at_normal a
  rw [h, dot_zero_right] at he
  have h1 := Ex_sq a
  rw [dot_self_eq, ha] at h1
  obtain ⟨x, hx⟩ := exists_of_Ex_ne_zero (h1.trans_ne one_ne_zero)
  have hp : 0 < |lin a x| := abs_pos.mpr (fun e => hx (by rw [e]; norm_num))
  have : 0 < Ex (fun y => |lin a y|) :=
    div_pos (sum_pos' (fun y _ => abs_nonneg _) ⟨x, mem_univ _, hp⟩) (by positivity)
  linarith

theorem direction_unit (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    dot (direction a) (direction a) = 1 := hat_self (chow_ne a ha)

theorem chow_eq (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    chow a = √(W a) • direction a := by
  have hp := hat_pos (chow_ne a ha)
  rw [direction, hat, ← chow_sq, smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

theorem Ex_direction (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    Ex (fun x => Real.sign (lin a x) * lin (direction a) x) = √(W a) := by
  rw [Ex_mul_lin]
  change dot (direction a) (chow a) = _
  rw [chow_eq a ha, dot_smul_right, direction_unit a ha, mul_one]

theorem direction_close (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (h : mass4 a ≤ 1/32) :
    dot (direction a - a) (direction a - a) ≤ 600000 * mass4 a := by
  have h1 := mul_le_mul_of_nonneg_right (sqrt_W_lower a ha h) (dot_self_nonneg (direction a - a))
  have hd : dot a a = 1 := (dot_self_eq a).trans ha
  have hm := (abs_le.mp (chow_mean a ha)).1
  rw [chow_eq a ha, dot_smul_right, dot_comm] at hm
  rw [dot_sub_self, direction_unit a ha, hd] at h1 ⊢
  linarith [(abs_le.mp (sqrt_W_close a ha)).2, mass4_nonneg a]

end
end Halfspace.Noise
