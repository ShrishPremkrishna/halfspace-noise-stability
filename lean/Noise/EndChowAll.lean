import Noise.EndAffine

/-! A scalar form valid for arbitrary bounds on the coordinates. -/
namespace Halfspace.Noise
open Real Finset

theorem affine_chow_all :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (a v : Fin n → ℝ) (s h : ℝ),
      ∑ i, a i ^ 2 = 1 → (∀ i, |a i| ≤ h) → dot v v ≤ 1 →
      Ex (fun x => Real.sign (lin a x - s) * lin v x) ≤
        k0 * exp (-s ^ 2 / 2) * dot a v + C * √h := by
  refine ⟨4200, by norm_num, ?_⟩
  intro n a v s h ha hl hv
  have hv' : √(dot v v) ≤ 1 := sqrt_le_one.mpr hv
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  have hp : 0 < h :=
    lt_of_lt_of_le (abs_pos.mpr (fun e => hi (by rw [e]; norm_num))) (hl i)
  rcases le_or_gt h (1 / 2) with hu | hu
  · have he := (le_abs_self _).trans (abs_dot_le v (affineChow a s - radialSlope s • a))
    have hb := he.trans (mul_le_of_le_one_left (sqrt_nonneg _) hv')
    have hh := hb.trans (affine_chow_bound a s ha hp hu hl)
    have h' : h ≤ √h := by nlinarith [sq_sqrt hp.le, sqrt_nonneg h]
    rw [Ex_mul_lin]
    rw [dot_sub_right, dot_smul_right, dot_comm v a] at hh
    unfold affineChow radialSlope at hh
    linarith
  · have h1 := Ex_cs (fun x => Real.sign (lin a x - s)) (lin v)
    rw [Ex_sq] at h1
    have h2 : Ex (fun x => Real.sign (lin a x - s) ^ 2) ≤ 1 := by
      refine le_trans (Ex_mono (G := fun _ => 1) fun x => ?_) (Ex_const _).le
      rcases Real.sign_apply_eq (lin a x - s) with e | e | e <;> rw [e] <;> norm_num
    have h3 := abs_dot_le a v
    rw [dot_self_eq, ha, sqrt_one, one_mul] at h3
    have h4 := (abs_le.mp (h3.trans hv')).1
    have hs := radialSlope_bounds s
    unfold radialSlope at hs
    have hh : 1 / 2 ≤ √h := by nlinarith [sq_sqrt hp.le, sqrt_nonneg h]
    nlinarith only [h1, mul_le_of_le_one_left (dot_self_nonneg v) h2, hv, hh,
      mul_le_mul_of_nonneg_left h4 hs.1.le, hs.2,
      sq_nonneg (Ex (fun x => Real.sign (lin a x - s) * lin v x) - 1)]

end Halfspace.Noise
