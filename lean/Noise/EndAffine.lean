import Noise.EndChow

/-! A uniform O(h) estimate on the affine Chow vector for h ≤ 1/2. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def affineChow (a : Fin n → ℝ) (s : ℝ) (i : Fin n) :=
  Ex fun x => Real.sign (lin a x - s) * sg (x i)

theorem affine_moment_upper (z : Fin n → ℝ) (s : ℝ)
    (hu : 1 / 2 ≤ √(dot z z)) (hu' : √(dot z z) ≤ 2) :
    Ex (fun x => |lin z x - s|) ≤ Q (-s) + radialSlope s * (√(dot z z) - 1) +
      4 * (√(dot z z) - 1) ^ 2 + 256 * mass4 z := by
  let u := √(dot z z)
  have hp : 0 < u := by unfold u; linarith
  have hn : z ≠ 0 := by
    intro h
    simp [h] at hu; linarith
  have h := (abs_le.mp (X.mean_error (hat z) ((dot_self_eq _).symm.trans (hat_self hn))
    (-s / u))).2
  have he : ∀ x, |lin z x - s| = u * |lin (hat z) x + -s / u| := by
    intro x
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, lin_hat]
    change |u * lin (hat z) x - s| = _
    congr 1; field_simp; ring
  have hh : mass4 (hat z) ≤ 16 * mass4 z := by
    rw [hat, mass4_smul]
    apply mul_le_mul_of_nonneg_right _ (mass4_nonneg _)
    have hi : u⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hp]; unfold u; linarith
    exact (pow_le_pow_left₀ (by positivity) hi 4).trans (by norm_num)
  have h1 := radial_taylor (-s) u hu
  rw [show radialSlope (-s) = radialSlope s by simp [radialSlope]] at h1
  rw [Ex_congr he, Ex_mul_left]
  change _ ≤ Q (-s) + radialSlope s * (u - 1) + 4 * (u - 1) ^ 2 + 256 * mass4 z
  have hh' : u * (8 * mass4 (hat z)) ≤ 2 * (8 * (16 * mass4 z)) :=
    mul_le_mul hu' (by linarith) (mul_nonneg (by norm_num) (mass4_nonneg _)) (by norm_num)
  unfold mass4 at hh' ⊢
  linarith only [h1, hh', mul_le_mul_of_nonneg_left h hp.le]

theorem affine_test (a v : Fin n → ℝ) (s : ℝ) (ha : ∑ i, a i ^ 2 = 1)
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 1 / 2) (hl : ∀ i, |a i| ≤ h) (hv : dot v v = 1) :
    dot v (affineChow a s - radialSlope s • a) ≤ 4200 * h := by
  let z := a + h • v
  let u := √(dot z z)
  have h1 : dot a a = 1 := (dot_self_eq a).trans ha
  have hc := abs_dot_le a v
  rw [h1, hv, sqrt_one, mul_one, abs_le] at hc
  have he : u ^ 2 = 1 + 2 * (h * dot a v) + h ^ 2 := by
    unfold u z
    rw [sq_sqrt (dot_self_nonneg _), dot_add_self, dot_smul_left, dot_smul_right,
      dot_smul_right, h1, hv]
    ring
  have hu0 : 0 ≤ u := sqrt_nonneg _
  have h2 : 1 - h ≤ u := by nlinarith [hc.1]
  have h3 : u ≤ 1 + h := by nlinarith [hc.2]
  have h4 : (u - 1) ^ 2 ≤ h ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h5 : radialSlope s * (u - 1) ≤ h * dot a v * radialSlope s + h ^ 2 := by
    have h6 : u - 1 ≤ h * dot a v + h ^ 2 := by nlinarith [sq_nonneg (u - 1)]
    nlinarith only [mul_le_mul_of_nonneg_left h6 (radialSlope_bounds s).1.le,
      mul_le_mul_of_nonneg_left (radialSlope_bounds s).2 (sq_nonneg h)]
  have hf : mass4 a ≤ h ^ 2 := X.fourth_le a ha hl
  have hz : mass4 z ≤ 16 * h ^ 2 := by
    refine (mass4_add_le a (h • v)).trans ?_
    rw [mass4_smul]
    have h6 := mass4_le_dot_sq v
    rw [hv, one_pow] at h6
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ h ^ 4) h6,
      pow_le_pow_of_le_one hp.le (by linarith : h ≤ 1) (by decide : 2 ≤ 4)]
  have hs : Ex (fun x => |lin a x - s|) + h * dot v (affineChow a s) ≤
      Ex (fun x => |lin z x - s|) := by
    unfold affineChow
    rw [← Ex_mul_lin, ← Ex_mul_left, ← Ex_add]
    refine Ex_mono fun x => ?_
    rw [← sign_mul_abs' (lin a x - s), show lin z x - s = (lin a x - s) + h * lin v x by
      unfold z; rw [lin_add, lin_smul]; ring, mul_left_comm h, ← mul_add]
    rcases Real.sign_apply_eq (lin a x - s) with e | e | e <;> rw [e] <;>
      simp only [zero_mul, one_mul, neg_one_mul] <;>
      first | exact le_abs_self _ | exact neg_le_abs _ | exact abs_nonneg _
  have hm := (abs_le.mp (X.mean_error a ha (-s))).1
  simp only [← sub_eq_add_neg] at hm
  have hh := affine_moment_upper z s (by change 1 / 2 ≤ u; linarith)
    (by change u ≤ 2; linarith)
  change _ ≤ Q (-s) + radialSlope s * (u - 1) + 4 * (u - 1) ^ 2 + 256 * mass4 z at hh
  rw [dot_sub_right, dot_smul_right, dot_comm v a]
  apply le_of_mul_le_mul_left _ hp
  unfold mass4 at hf
  linarith only [hs, hm, hf, hz, hh, h4, h5, sq_nonneg h]

theorem affine_chow_bound (a : Fin n → ℝ) (s : ℝ) (ha : ∑ i, a i ^ 2 = 1)
    {h : ℝ} (hp : 0 < h) (hu : h ≤ 1 / 2) (hl : ∀ i, |a i| ≤ h) :
    √(dot (affineChow a s - radialSlope s • a) (affineChow a s - radialSlope s • a)) ≤
      4200 * h := by
  let v := affineChow a s - radialSlope s • a
  change √(dot v v) ≤ _
  by_cases hv : v = 0
  · rw [hv, dot_zero_left, sqrt_zero]; positivity
  have ht : dot (hat v) v ≤ 4200 * h := affine_test a _ s ha hp hu hl (hat_self hv)
  rw [hat_dot, inv_mul_le_iff₀ (hat_pos hv)] at ht
  conv_lhs at ht => rw [← mul_self_sqrt (dot_self_nonneg v)]
  exact le_of_mul_le_mul_left ht (hat_pos hv)

end
end Halfspace.Noise
