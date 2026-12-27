import Noise.RotateChow

/-! Moment bounds and the cost of replacing the original sign. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

theorem direction_bound (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (h : mass4 a ≤ 1/32) {δ : ℝ} (hd : ∀ i, |a i| ≤ δ) (i : Fin n) :
    |direction a i| ≤ 801 * δ := by
  have hδ := (abs_nonneg _).trans (hd i)
  have h1 := (sq_le_dot _ i).trans (direction_close a ha h)
  rw [Pi.sub_apply] at h1
  have h2 : mass4 a ≤ δ ^ 2 := X.fourth_le a ha hd
  have h3 : |direction a i - a i| ≤ 800 * δ := by
    nlinarith [sq_abs (direction a i - a i), abs_nonneg (direction a i - a i)]
  linarith [abs_sub_abs_le_abs_sub (direction a i) (a i), hd i]

theorem direction_fourth (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (h : mass4 a ≤ 1/32) : mass4 (direction a) ≤ 100000000000 * mass4 a := by
  have he := mass4_add_le (direction a - a) a
  rw [sub_add_cancel] at he
  have h1 := (mass4_le_dot_sq (direction a - a)).trans
    (pow_le_pow_left₀ (dot_self_nonneg _) (direction_close a ha h) 2)
  nlinarith [mass4_nonneg a]

theorem disagreement (a u : Fin n → ℝ) (x : Cube n)
    (h : Real.sign (lin a x) ≠ Real.sign (lin u x)) :
    |lin u x| ≤ |lin (u - a) x| := by
  rw [lin_sub]
  rcases lt_trichotomy (lin u x) 0 with hu | hu | hu
  · have ha : 0 ≤ lin a x := le_of_not_gt fun ha =>
      h (by rw [Real.sign_of_neg ha, Real.sign_of_neg hu])
    rw [abs_of_neg hu, abs_of_neg (by linarith)]
    linarith
  · rw [hu, abs_zero]; exact abs_nonneg _
  · have ha : lin a x ≤ 0 := le_of_not_gt fun ha =>
      h (by rw [Real.sign_of_pos ha, Real.sign_of_pos hu])
    rw [abs_of_pos hu, abs_of_pos (by linarith)]
    linarith

theorem Ex_abs_lin_third (z : Fin n → ℝ) :
    Ex (fun x => |lin z x| ^ 3) ≤ 2 * dot z z * √(dot z z) := by
  have h0 := dot_self_nonneg z
  have h := Ex_cs (fun x => |lin z x|) (fun x => lin z x ^ 2)
  have e : ∀ x : ℝ, |x| * x ^ 2 = |x| ^ 3 := fun x => by
    rw [pow_succ |x| 2, sq_abs, mul_comm]
  simp only [e, sq_abs, ← pow_mul, show 2 * 2 = 4 from rfl, Ex_sq, Ex_four] at h
  have h1 : 0 ≤ ∑ i, z i ^ 4 := mass4_nonneg z
  have hs : (Ex (fun x => |lin z x| ^ 3)) ^ 2 ≤ (2 * dot z z * √(dot z z)) ^ 2 := by
    rw [mul_pow, sq_sqrt h0]
    nlinarith [mul_nonneg h0 h1, pow_nonneg h0 3]
  exact le_of_sq_le_sq hs (by positivity)

theorem direction_third (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (h : mass4 a ≤ 1/32) :
    Ex (fun x => |lin (direction a - a) x| ^ 3) ≤ 1000000000 * mass4 a * √(mass4 a) := by
  have h0 := mass4_nonneg a
  have hd := direction_close a ha h
  have hs : √(dot (direction a - a) (direction a - a)) ≤ 800 * √(mass4 a) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow, sq_sqrt h0]
    exact ⟨by positivity, by linarith⟩
  calc
    _ ≤ _ := Ex_abs_lin_third _
    _ ≤ 2 * (600000 * mass4 a) * (800 * √(mass4 a)) :=
      mul_le_mul (by linarith) hs (sqrt_nonneg _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg h0 (sqrt_nonneg (mass4 a))]

def Z (u : Fin n → ℝ) := lin (fun i => u i ^ 3)

theorem Z_sq_le (u : Fin n → ℝ) {m : ℝ} (hm : ∀ i, |u i| ≤ m) :
    Ex (fun x => Z u x ^ 2) ≤ m ^ 2 * mass4 u := by
  rw [Z, Ex_sq, dot_self_eq, mass4, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hm i) 2
  rw [sq_abs] at h
  rw [show (u i ^ 3) ^ 2 = u i ^ 2 * u i ^ 4 by ring]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem Ex_abs_Z (u : Fin n → ℝ) {m : ℝ} (hm0 : 0 ≤ m) (hm : ∀ i, |u i| ≤ m) :
    Ex (fun x => |Z u x|) ≤ m * √(mass4 u) := by
  have h := Ex_cs (fun x => |Z u x|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Ex_const] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (mass4_nonneg u)]
  exact h.trans (Z_sq_le u hm)

theorem Ex_sign_Z (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    Ex (fun x => Real.sign (lin a x) * Z (direction a) x) = mass4 (direction a) * √(W a) := by
  rw [Z, Ex_mul_lin]
  change dot _ (chow a) = _
  rw [chow_eq a ha, dot_smul_right, mul_comm, dot, mass4]
  congr 1

end
end Halfspace.Noise
