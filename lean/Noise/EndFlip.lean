import Noise.EndMask
import Noise.KernelProbability
import Half.Threshold

/-! The mask identity for strict affine halfspaces. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def flipBits (I : Cube n) : Cube n ≃ Cube n where
  toFun x i := if I i then !(x i) else x i
  invFun x i := if I i then !(x i) else x i
  left_inv x := by funext i; cases h : I i <;> simp [h]
  right_inv x := by funext i; cases h : I i <;> simp [h]

theorem flipBits_apply (I x : Cube n) (i : Fin n) :
    flipBits I x i = if I i then !(x i) else x i := rfl

theorem flipBits_comm (I x : Cube n) : flipBits I x = flipBits x I := by
  funext i
  rw [flipBits_apply, flipBits_apply]
  cases I i <;> cases x i <;> rfl

theorem mask_flipLaw (d : ℝ) (x I : Cube n) :
    flipLaw (1 - 2 * d ^ 2) x (flipBits x I) = maskWeight d I := by
  refine prod_congr rfl fun i _ => ?_
  rw [flipBits_apply]
  cases x i <;> cases I i <;> norm_num <;> ring

theorem T_mask (d : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    T (1 - 2 * d ^ 2) f x = ∑ I, maskWeight d I * f (flipBits I x) := by
  rw [T_eq_flipLaw, ← (flipBits x).sum_comp]
  exact sum_congr rfl fun I _ => by rw [mask_flipLaw, flipBits_comm]

theorem lin_flipBits (a : Fin n → ℝ) (I x : Cube n) :
    lin a (flipBits I x) = lin a x - 2 * lin (maskVec a I) x := by
  simp only [lin, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [maskVec, flipBits_apply]
  cases I i <;> simp [sg_not]; ring

def maskSign (a : Fin n → ℝ) (I x : Cube n) := Real.sign (lin (maskVec a I) x)
def meanSign (a : Fin n → ℝ) (d : ℝ) (x : Cube n) :=
  ∑ I, maskWeight d I * maskSign a I x

theorem maskSign_flip (a : Fin n → ℝ) (I x : Cube n) :
    maskSign a I (flipBits I x) = -maskSign a I x := by
  have e : maskVec (maskVec a I) I = maskVec a I := by
    funext i; cases h : I i <;> simp [maskVec, h]
  rw [maskSign, maskSign, lin_flipBits, e, show ∀ y : ℝ, y - 2 * y = -y by intro; ring,
    Real.sign_neg]

private theorem sign_flip_identity (u v : ℝ) (hu : u ≠ 0) (hv : u - 2 * v ≠ 0) :
    1 - Real.sign u * Real.sign (u - 2 * v) =
    (Real.sign u - Real.sign (u - 2 * v)) * Real.sign v := by
  rcases lt_or_gt_of_ne hu with h | h <;> rcases lt_or_gt_of_ne hv with h' | h'
  · rw [Real.sign_of_neg h, Real.sign_of_neg h']; ring
  · rw [Real.sign_of_neg h, Real.sign_of_pos h', Real.sign_of_neg (show v < 0 by linarith)]; ring
  · rw [Real.sign_of_pos h, Real.sign_of_neg h', Real.sign_of_pos (show 0 < v by linarith)]; ring
  · rw [Real.sign_of_pos h, Real.sign_of_pos h']; ring

theorem mask_disagreement (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s)
    (I : Cube n) (f : Cube n → ℝ) (hf : ∀ x, f x = Real.sign (lin a x - s)) :
    1 - Ex (fun x => f x * f (flipBits I x)) = 2 * Ex (fun x => f x * maskSign a I x) := by
  have e (x : Cube n) : 1 - f x * f (flipBits I x) =
      f x * maskSign a I x - f (flipBits I x) * maskSign a I x := by
    have h := sub_ne_zero.mpr (hs (flipBits I x))
    rw [hf, hf, lin_flipBits, sub_right_comm, maskSign, ← sub_mul]
    rw [lin_flipBits, sub_right_comm] at h
    exact sign_flip_identity _ _ (sub_ne_zero.mpr (hs x)) h
  have h := Ex_congr e
  have h' := Ex_equiv (flipBits I) (fun x => f x * maskSign a I x)
  simp only [maskSign_flip, mul_neg, Ex_neg] at h'
  rw [Ex_sub, Ex_const, Ex_sub] at h
  linarith

theorem end_disagreement (a : Fin n → ℝ) (s d : ℝ) (hs : ∀ x, lin a x ≠ s) :
    1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x - s)) =
      2 * Ex (fun x => Real.sign (lin a x - s) * meanSign a d x) := by
  let f (x : Cube n) := Real.sign (lin a x - s)
  rw [stab_eq_kernel]
  change 1 - Ex (fun x => f x * T (1 - 2 * d ^ 2) f x) =
    2 * Ex (fun x => f x * meanSign a d x)
  simp only [T_mask, meanSign, mul_sum, mul_left_comm (f _)]
  rw [Ex_sum univ (fun I x => maskWeight d I * (f x * f (flipBits I x))),
    Ex_sum univ (fun I x => maskWeight d I * (f x * maskSign a I x))]
  simp only [Ex_mul_left]
  conv_lhs => lhs; rw [← maskWeight_total n d]
  rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hh := mask_disagreement a s hs I f (fun _ => rfl)
  linarith only [congrArg (fun t => maskWeight d I * t) hh]

end
end Halfspace.Noise
