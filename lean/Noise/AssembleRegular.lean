import Noise.AssembleTests

/-! Collect the dimension-free consequences of regularity. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h : ℝ}

structure RegularInput (a : Fin n → ℝ) (h : ℝ) : Prop where
  unit : ∑ i, a i^2 = 1
  bound : ∀ i, |a i| ≤ h
  pos : 0 < h
  small : h ≤ 1/3000

namespace RegularInput
variable (p : RegularInput a h)
include p

lemma one : h ≤ 1 := p.small.trans (by norm_num)
lemma beta : mass4 a ≤ h^2 := X.fourth_le a p.unit p.bound
lemma beta' : mass4 a ≤ h := p.beta.trans (by nlinarith [p.pos, p.one])
lemma tiny : mass4 a ≤ 1/32 := p.beta'.trans (p.small.trans (by norm_num))
lemma root : √(mass4 a) ≤ h := sqrt_le_iff.mpr ⟨p.pos.le, p.beta⟩
lemma unit_u : ∑ i, direction a i ^ 2 = 1 := (dot_self_eq _).symm.trans (direction_unit a p.unit)
lemma max_u : ∀ i, |direction a i| ≤ 801*h := direction_bound a p.unit p.tiny p.bound
lemma B : mass4 (direction a) ≤ 100000000000 * mass4 a := direction_fourth a p.unit p.tiny
lemma root_u : √(mass4 (direction a)) ≤ 801*h :=
  sqrt_le_iff.mpr ⟨by have := p.pos; positivity, X.fourth_le _ p.unit_u p.max_u⟩
lemma len : |√(W a) - k0| ≤ 72000 * h :=
  (sqrt_W_close a p.unit).trans (mul_le_mul_of_nonneg_left p.beta' (by norm_num))

lemma mean_abs : Ex (fun x => |lin (direction a - a) x|) ≤ 800*h := by
  have hz := Ex_cs (fun x => |lin (direction a - a) x|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, Ex_const, Ex_sq] at hz
  apply le_of_sq_le_sq _ (by have := p.pos; positivity)
  linarith [direction_close a p.unit p.tiny, p.beta, mass4_nonneg a]

lemma mean_third : Ex (fun x => |lin (direction a - a) x|^3) ≤ 1000000000 * h * mass4 a := by
  refine (direction_third a p.unit p.tiny).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p.root (by norm_num)) (mass4_nonneg _)

lemma mean_weighted :
    Ex (fun x => |Z (direction a) x| * |lin (direction a - a) x|^2) ≤
      10^12 * h * mass4 a := by
  have hz := Z_sq_le _ p.max_u
  have hp := p.pos
  have h0 := mass4_nonneg a
  have hu := mass4_nonneg (direction a)
  have hZ : Ex (fun x => (Z (direction a) x)^2) ≤ (801*h)^4 := by
    refine hz.trans ?_
    rw [show (801*h)^4 = (801*h)^2 * (801*h)^2 by ring]
    exact mul_le_mul_of_nonneg_left (X.fourth_le _ p.unit_u p.max_u) (sq_nonneg _)
  have h4 : Ex (fun x => lin (direction a - a) x ^ 4) ≤ (1200000 * mass4 a)^2 := by
    rw [Ex_four]
    have hx := pow_le_pow_left₀ (dot_self_nonneg _) (direction_close a p.unit p.tiny) 2
    have hy : 0 ≤ ∑ i, (direction a - a) i ^ 4 := mass4_nonneg _
    linarith [sq_nonneg (mass4 a)]
  have hc := Ex_cs (fun x => |Z (direction a) x|) (fun x => |lin (direction a - a) x|^2)
  simp only [sq_abs, ← pow_mul, show 2*2=4 from rfl] at hc ⊢
  calc
    _ ≤ (801*h)^2 * (1200000 * mass4 a) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ← pow_mul, show 2*2=4 from rfl]
      exact hc.trans (mul_le_mul hZ h4 (Ex_nonneg fun _ => by positivity) (by positivity))
    _ ≤ _ := by
      have h2 := mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith [p.one]) h0
      linarith [mul_nonneg hp.le h0]

end RegularInput

lemma different_sign_cost (a u : Fin n → ℝ) (x : Cube n) (q : ℝ → ℝ) {M : ℝ} {j : ℕ}
    (hM : 0 ≤ M) (hq : ∀ z, |q z| ≤ M * |z|^j) :
    |Real.sign (lin a x) * q (lin u x) - Real.sign (lin u x) * q (lin u x)| ≤
      2 * M * |lin (u-a) x|^j := by
  by_cases he : Real.sign (lin a x) = Real.sign (lin u x)
  · rw [he, sub_self, abs_zero]; positivity
  rw [← sub_mul, abs_mul, mul_assoc]
  have hs : |Real.sign (lin a x) - Real.sign (lin u x)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [sign_bound (lin a x), sign_bound (lin u x)])
  exact mul_le_mul hs ((hq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (disagreement _ _ _ he) _) hM)) (abs_nonneg _) (by norm_num)

end
end Halfspace.Noise
