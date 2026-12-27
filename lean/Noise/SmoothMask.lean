import Noise.SmoothSpec

/-! Conditional independence and Bernoulli covariance by finite products. -/

namespace Halfspace.Noise.Smoothing
open Real Finset
noncomputable section
variable {N : ℕ}

def exchange (I : Cube N) : Cube N × Cube N ≃ Cube N × Cube N where
  toFun p := (fun i => if I i then p.1 i else p.2 i, fun i => if I i then p.2 i else p.1 i)
  invFun p := (fun i => if I i then p.1 i else p.2 i, fun i => if I i then p.2 i else p.1 i)
  left_inv p := by ext i <;> cases h : I i <;> simp [h]
  right_inv p := by ext i <;> cases h : I i <;> simp [h]

theorem conditional_independence (a : Fin N → ℝ) (I : Cube N) (H : ℝ → ℝ → ℝ) :
    Ex (fun x => H (lin (unflipped a I) x) (lin (maskVec a I) x)) =
    Ex (fun x => Ex (fun y => H (lin (unflipped a I) y) (lin (maskVec a I) x))) := by
  let h (p : Cube N × Cube N) := H (lin (unflipped a I) p.1) (lin (maskVec a I) p.1)
  have he (x y : Cube N) : h (exchange I (x,y)) =
      H (lin (unflipped a I) y) (lin (maskVec a I) x) := by
    unfold h lin
    congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;>
      cases hi : I i <;> simp [exchange, unflipped, maskVec, hi]
  have hs := (exchange I).sum_comp h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  simp only [he, h] at hs
  conv_lhs => arg 1; ext x; rw [← Ex_const (n := N) (H _ _)]
  simp only [Ex, ← sum_div]
  rw [hs]

theorem lin_split (a : Fin N → ℝ) (I x : Cube N) :
    lin a x = lin (unflipped a I) x + lin (maskVec a I) x := by
  unfold lin
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : I i <;> simp [unflipped, maskVec, h]

theorem mask_pair (a : Fin N → ℝ) (d b : ℝ) :
    stab (1 - 2 * d ^ 2) (fun x => g (lin a x / b)) =
      average a d (fun I => conditional a I b) := by
  rw [stab_eq_kernel]
  change Ex (fun x => g (lin a x / b) * T (1 - 2 * d ^ 2) (fun y => g (lin a y / b)) x) = _
  simp only [T_mask, mul_sum, mul_left_comm (g _) (maskWeight _ _)]
  rw [Ex_sum univ (fun I x => maskWeight d I *
    (g (lin a x / b) * g (lin a (flipBits I x) / b)))]
  unfold average conditional
  refine sum_congr rfl fun I _ => ?_
  rw [Ex_mul_left, ← conditional_independence a I (pair b)]
  refine congrArg (fun z => maskWeight d I * z) (Ex_congr fun x => ?_)
  rw [lin_flipBits, lin_split a I, pair, show ∀ x y : ℝ, x + y - 2 * y = x - y by intro x y; ring]

def centered (d : ℝ) (u : Bool) := (if u then (1 : ℝ) else 0) - d ^ 2

theorem centered_product (d : ℝ) (i : Fin N) (f : Fin N → Bool → ℝ) :
    (∑ I : Cube N, maskWeight d I * (centered d (I i) * ∏ j, f j (I j))) =
      d ^ 2 * (1 - d ^ 2) * (f i true - f i false) *
      ∏ j ∈ univ.erase i, (d ^ 2 * f j true + (1 - d ^ 2) * f j false) := by
  let h (j : Fin N) (u : Bool) := if j = i then centered d u * f j u else f j u
  have e (I : Cube N) : centered d (I i) * ∏ j, f j (I j) = ∏ j, h j (I j) := by
    rw [← mul_prod_erase univ (fun j => f j (I j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => h j (I j)) (mem_univ i), ← mul_assoc]
    have eq : h i (I i) = centered d (I i) * f i (I i) := ite_eq_left rfl
    rw [eq]
    exact congrArg (fun z => centered d (I i) * f i (I i) * z)
      (prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm)
  simp only [e, maskWeight_prod]
  rw [← mul_prod_erase univ (fun j => d ^ 2 * h j true + (1 - d ^ 2) * h j false)
    (mem_univ i)]
  apply congrArg₂ (· * ·)
  · simp [h, centered]; ring
  · exact prod_congr rfl fun j hj => by simp only [h, ite_eq_right (mem_erase.mp hj).1]

theorem centered_one (d : ℝ) (i : Fin N) :
    (∑ I : Cube N, maskWeight d I * centered d (I i)) = 0 := by
  simpa using centered_product d i (fun _ _ => 1)

theorem centered_two (d : ℝ) (i j : Fin N) :
    (∑ I : Cube N, maskWeight d I * (centered d (I i) * centered d (I j))) =
      if i = j then d ^ 2 * (1 - d ^ 2) else 0 := by
  let f (l : Fin N) (u : Bool) := if l = j then centered d u else 1
  have e (I : Cube N) : ∏ l, f l (I l) = centered d (I j) := by simp [f]
  have h := centered_product d i f
  simp only [e] at h
  rw [h]
  split_ifs with hij
  · subst j
    have hp : (∏ l ∈ univ.erase i, (d ^ 2 * f l true + (1 - d ^ 2) * f l false)) = 1 := by
      refine prod_eq_one fun l hl => ?_
      simp [f, (mem_erase.mp hl).1]
    rw [hp]
    simp [f, centered]
  · simp [f, hij]

theorem q_center (a : Fin N → ℝ) (ha : ∑ i, a i ^ 2 = 1) (d : ℝ) (I : Cube N) :
    q a I - d ^ 2 = ∑ i, a i ^ 2 * centered d (I i) := by
  unfold q centered
  rw [show d ^ 2 = (∑ i, a i ^ 2) * d ^ 2 by rw [ha, one_mul]] -- simplify the unit factor below
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ha, one_mul]
  cases h : I i <;> simp [maskVec, h]
  ring

theorem q_mean (a : Fin N → ℝ) (ha : ∑ i, a i ^ 2 = 1) (d : ℝ) :
    (∑ I, maskWeight d I * q a I) = d ^ 2 := by
  have e (I : Cube N) : q a I = (∑ i, a i ^ 2 * centered d (I i)) + d ^ 2 :=
    sub_eq_iff_eq_add.mp (q_center a ha d I)
  simp only [e, mul_add, sum_add_distrib, ← sum_mul, maskWeight_total, one_mul, mul_sum,
    mul_left_comm (maskWeight _ _) (_ ^ 2)]
  rw [sum_comm]
  simp only [← mul_sum, centered_one, mul_zero, sum_const_zero, zero_add]

theorem q_variance (a : Fin N → ℝ) (d : ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    (∑ I, maskWeight d I * (q a I - d ^ 2) ^ 2) =
      d ^ 2 * (1 - d ^ 2) * ∑ i, a i ^ 4 := by
  have eq (I : Cube N) : maskWeight d I * (q a I - d ^ 2) ^ 2 =
      ∑ i, ∑ j, (a i ^ 2 * a j ^ 2) *
        (maskWeight d I * (centered d (I i) * centered d (I j))) := by
    rw [q_center a ha, sq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [eq]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, centered_two, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

theorem mask_bounds : MaskBounds := by
  refine ⟨mask_pair, q_variance, fun a d ha => ?_⟩
  simp only [sparseMean, Ex_sq, dot_self_eq]
  exact q_mean a ha d

end
end Halfspace.Noise.Smoothing
