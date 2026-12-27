import Noise.Kernel
import Half.Threshold

/-! Odd lift of an arbitrary function. Pair each vertex with its antipode. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def lift (f : Cube n → ℝ) (x : Cube (n + 1)) : ℝ :=
  if x 0 then f (Fin.tail x) else -f (neg (Fin.tail x))

theorem lift_pos (f : Cube n → ℝ) (x : Cube n) : lift f (Fin.cons true x) = f x := by
  simp [lift]

theorem lift_neg (f : Cube n → ℝ) (x : Cube n) : lift f (Fin.cons false (neg x)) = -f x := by
  have h : neg (neg x) = x := by funext i; simp [neg]
  simp [lift, h]

theorem Ex_pair (F : Cube (n + 1) → ℝ) :
    Ex F = Ex (fun x : Cube n => (F (Fin.cons true x) + F (Fin.cons false (neg x))) / 2) := by
  rw [Ex_succ, Ex_div, Ex_add, Ex_div, Ex_add,
    Ex_equiv neg (fun x => F (Fin.cons false x))]

theorem kernel_cons (r : ℝ) (b c : Bool) (x y : Cube n) :
    kernel r (Fin.cons b x) (Fin.cons c y) =
      (1 + r * sg b * sg c) * kernel r x y := by
  simp [kernel, Fin.prod_univ_succ]

theorem kernel_neg_left (r : ℝ) (x y : Cube n) : kernel r (neg x) y = kernel (-r) x y := by
  simp only [kernel, sg_neg, mul_neg, neg_mul]

theorem kernel_neg_right (r : ℝ) (x y : Cube n) : kernel r x (neg y) = kernel (-r) x y := by
  rw [kernel_comm, kernel_neg_left, kernel_comm]

theorem stab_lift (r : ℝ) (f : Cube n → ℝ) :
    stab r (lift f) = (1+r) / 2 * stab r f - (1-r) / 2 * stab (-r) f := by
  simp only [stab_eq_kernel]
  rw [Ex_pair]
  simp only [← Ex_mul_left, ← Ex_sub]
  refine Ex_congr fun x => ?_
  rw [Ex_pair, Ex_pair, ← Ex_add, ← Ex_div]
  refine Ex_congr fun y => ?_
  simp only [kernel_cons, lift_pos, lift_neg, kernel_neg_left, kernel_neg_right, neg_neg,
    show sg true = 1 from rfl, show sg false = -1 from rfl]
  ring

theorem stab_lift_le {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (f : Cube n → ℝ) :
    stab r (lift f) ≤ stab r f := by
  have h : 0 ≤ stab r f + stab (-r) f := by
    rw [stab, stab, ← sum_add_distrib]
    refine sum_nonneg fun A _ => ?_
    rw [← add_mul]
    refine mul_nonneg ?_ (sq_nonneg _)
    have e := neg_le_abs ((-r) ^ A.card)
    rw [abs_pow, abs_neg, abs_of_nonneg hr] at e
    linarith
  rw [stab_lift]
  linarith [mul_nonneg (sub_nonneg.mpr hr') h]

theorem stab_sign_smul (r : ℝ) (a : Fin n → ℝ) {c : ℝ} (hc : 0 < c) :
    stab r (fun x => Real.sign (lin (c • a) x)) = stab r (fun x => Real.sign (lin a x)) := by
  simp only [lin_smul, sign_smul hc]

theorem lift_sign (a : Fin n → ℝ) (s : ℝ) :
    lift (fun x => Real.sign (lin a x - s)) =
      (fun x : Cube (n + 1) => Real.sign (lin (Fin.cons (-s) a) x)) := by
  funext x
  have e := lin_cons (Fin.cons (-s) a : Fin (n + 1) → ℝ) (x 0) (Fin.tail x)
  rw [Fin.cons_self_tail] at e
  rw [lift, e]
  cases x 0 <;> simp only [Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ite_false,
    ite_true, lin_neg, ← Real.sign_neg, show sg true = 1 from rfl, show sg false = -1 from rfl]
    <;> congr 1 <;> ring

end
end Halfspace.Noise
