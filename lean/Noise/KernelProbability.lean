import Noise.Kernel

/-! Interpret the density against the uniform cube as independent flips. -/
namespace Halfspace.Noise
open Finset
noncomputable section
variable {n : ℕ}

def flipLaw (r : ℝ) (x y : Cube n) : ℝ :=
  ∏ i, if x i = y i then (1+r)/2 else (1-r)/2

theorem flipLaw_eq (r : ℝ) (x y : Cube n) :
    flipLaw r x y = kernel r x y / 2^n := by
  have h (b c : Bool) : (if b = c then (1+r)/2 else (1-r)/2) =
      (1 + r * sg b * sg c)/2 := by
    cases b <;> cases c <;> simp [sg, sub_eq_add_neg]
  simp only [flipLaw, h, prod_div_distrib, prod_const, card_univ, Fintype.card_fin, kernel]

theorem flipLaw_nonneg {r : ℝ} (hr : |r| ≤ 1) (x y : Cube n) : 0 ≤ flipLaw r x y := by
  rw [flipLaw_eq]
  exact div_nonneg (kernel_nonneg hr x y) (by positivity)

theorem flipLaw_total (r : ℝ) (x : Cube n) : ∑ y, flipLaw r x y = 1 := by
  simp only [flipLaw_eq, ← sum_div]
  exact kernel_mean r x

theorem T_eq_flipLaw (r : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    T r f x = ∑ y, flipLaw r x y * f y := by
  simp only [T, Ex, flipLaw_eq, div_mul_eq_mul_div, ← sum_div]

theorem stab_eq_noise (r : ℝ) (f : Cube n → ℝ) :
    stab r f = Ex (fun x => ∑ y, flipLaw r x y * (f x * f y)) := by
  rw [stab_eq_kernel]
  refine Ex_congr fun x => ?_
  change f x * T r f x = _
  rw [T_eq_flipLaw, mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem stab_eq_one_sub_twice (r : ℝ) (f : Cube n → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    stab r f = 1 - 2 * Ex (fun x => ∑ y, if f x = f y then 0 else flipLaw r x y) := by
  have e (x y : Cube n) : flipLaw r x y * (f x * f y) =
      flipLaw r x y - 2 * (if f x = f y then 0 else flipLaw r x y) := by
    rcases hf x with h | h <;> rcases hf y with k | k <;> rw [h,k] <;> norm_num <;> ring
  simp only [stab_eq_noise, e, sum_sub_distrib, flipLaw_total, ← mul_sum, Ex_sub,
    Ex_const, Ex_mul_left]

theorem threshold_boolean (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) (x : Cube n) :
    threshold a s b x = 1 ∨ threshold a s b x = -1 := by
  unfold threshold
  split_ifs with h
  · exact hb
  · rcases lt_or_gt_of_ne (sub_ne_zero.mpr h) with hx | hx
    · exact Or.inr (Real.sign_of_neg hx)
    · exact Or.inl (Real.sign_of_pos hx)

end
end Halfspace.Noise
