import Noise.SteinComparison
import Noise.SteinHermite

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

/-- Subtract the cubic error of the trapezoid rule and apply the mean value theorem
twice. This only uses a Lipschitz bound on the third derivative. -/
lemma trapezoid_remainder {F : ℝ → ℝ} {C : ℝ}
    (h1 : Differentiable ℝ F) (h2 : Differentiable ℝ (deriv F))
    (h3 : Differentiable ℝ (d2 F)) (hC : 0 ≤ C) (hl : Lip (d3 F) C) (x y : ℝ) :
    |F y - F x - (y - x) / 2 * (deriv F x + deriv F y) + (y - x) ^ 3 / 12 * d3 F x| ≤
      C / 2 * |y - x| ^ 4 := by
  let T := fun z => F z - F x - (z - x) / 2 * (deriv F x + deriv F z) +
    (z - x) ^ 3 / 12 * d3 F x
  let U := fun z => (deriv F z - deriv F x) / 2 - (z - x) / 2 * d2 F z +
    (z - x) ^ 2 / 4 * d3 F x
  have dt (z : ℝ) : HasDerivAt T (U z) z := by
    have hd := (hasDerivAt_id' z).sub_const x
    refine ((((h1 z).hasDerivAt.sub_const (F x)).sub ((hd.div_const 2).mul
      ((h2 z).hasDerivAt.const_add (deriv F x)))).add
      (((hd.pow 3).div_const 12).mul_const (d3 F x))).congr_deriv ?_
    simp only [U, d2, Nat.cast_ofNat]
    ring
  have du (z : ℝ) : HasDerivAt U ((z - x) / 2 * (d3 F x - d3 F z)) z := by
    have hd := (hasDerivAt_id' z).sub_const x
    refine (((((h2 z).hasDerivAt.sub_const (deriv F x)).div_const 2).sub
      ((hd.div_const 2).mul (h3 z).hasDerivAt)).add
      (((hd.pow 2).div_const 4).mul_const (d3 F x))).congr_deriv ?_
    simp only [d3, d2, Nat.cast_ofNat]
    ring
  have hu (z : ℝ) (hz : |z - x| ≤ |y - x|) : |U z| ≤ C / 2 * |y - x| ^ 3 := by
    have h := local_mvt (x := x) (y := z) (C := C / 2 * |y - x| ^ 2) du (by
      intro w hw
      have hwy := hw.trans hz
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hh := hl x w
      rw [abs_sub_comm x w] at hh
      calc
        _ ≤ |y - x| / 2 * (C * |y - x|) := by
          apply mul_le_mul (by gcongr) (hh.trans (mul_le_mul_of_nonneg_left hwy hC))
            (abs_nonneg _) (by positivity)
        _ = _ := by ring)
    rw [show U x = 0 by simp [U], sub_zero] at h
    rw [pow_succ, ← mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have h := local_mvt (x := x) (y := y) dt hu
  rw [show T x = 0 by simp [T], sub_zero, mul_assoc, ← pow_succ] at h
  exact h

variable {n : ℕ}

lemma corrected_difference (u : Fin n → ℝ) (i : Fin n) {F : ℝ → ℝ} {C : ℝ}
    (h1 : Differentiable ℝ F) (h2 : Differentiable ℝ (deriv F))
    (h3 : Differentiable ℝ (d2 F)) (hC : 0 ≤ C) (hl : Lip (d3 F) C) :
    |Ex (fun x => F (lin u x) * sg (x i)) - u i * Ex (fun x => deriv F (lin u x)) +
      u i ^ 3 / 3 * Ex (fun x => d3 F (lin u x))| ≤ 4 * C * |u i| ^ 4 := by
  have hav : Ex (fun x => (deriv F (lin u x) + deriv F (lin u (fl i x))) / 2) =
      Ex (fun x => deriv F (lin u x)) := by
    rw [Ex_div, Ex_add, Ex_equiv (fl i) (fun x => deriv F (lin u x))]
    ring
  rw [← flip_mean i (fun x => F (lin u x)), ← hav, ← Ex_mul_left, ← Ex_mul_left,
    ← Ex_sub, ← Ex_add]
  refine Ex_abs_bound fun x => ?_
  have ht := trapezoid_remainder h1 h2 h3 hC hl (lin u x) (lin u (fl i x))
  rw [lin_fl, sub_right_comm (lin u x) (2 * _) (lin u x), sub_self, zero_sub,
    abs_neg, abs_mul, abs_mul, abs_sg, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  rw [lin_fl]
  cases e : x i <;> rw [e] at ht <;> norm_num [sg] at ht ⊢ <;>
    rw [abs_le] <;> rw [abs_le] at ht <;> constructor <;> linarith

end
end Halfspace.Noise
