import Noise.SmoothMask
import Noise.EndDamping

/-! Unflipped characteristic products. Factoring out a common sine-square
damping leaves two products with all entries in the closed unit ball. -/

namespace Halfspace.Noise.Smoothing
open Real Finset
noncomputable section

variable {N : ℕ}

theorem cos_scalar (x : ℝ) :
    |cos x - exp (-x ^ 2 / 2)| ≤ 2 * x ^ 4 := by
  rcases le_or_gt |x| 1 with hx | hx
  · have a := Real.cos_bound hx
    rw [Even.pow_abs (by decide : Even 4)] at a
    have h : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
    have e := abs_exp_sub_one_sub_id_le (x := -x ^ 2 / 2) (by
      rw [abs_div, abs_neg, abs_of_nonneg (sq_nonneg x)]
      norm_num; linarith)
    rw [abs_le] at a e ⊢
    constructor <;> linarith [show 0 ≤ x ^ 4 by positivity]
  · have h : 1 ≤ x ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      exact one_le_pow₀ hx.le
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (exp_pos _)]
    linarith [abs_cos_le_one x, (one_sub_exp_bounds x).1]

def damp (x : ℝ) := exp (sin x ^ 2 / 2)

theorem damp_cos (x : ℝ) : |damp x * cos x| ≤ 1 := by
  have h : |cos x| ≤ exp (-(sin x ^ 2 / 2)) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rw [sq_abs, sq (exp _), ← exp_add]
    linarith [add_one_le_exp (-(sin x ^ 2 / 2) + -(sin x ^ 2 / 2)), sin_sq_add_cos_sq x]
  rw [damp, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans ?_
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem damp_gauss (x : ℝ) : |damp x * exp (-x ^ 2 / 2)| ≤ 1 := by
  rw [damp, ← exp_add, abs_of_pos (exp_pos _), exp_le_one_iff]
  linarith [sin_sq_le_sq (x := x)]

theorem damp_diff (x : ℝ) :
    |damp x * cos x - damp x * exp (-x ^ 2 / 2)| ≤ 2 * exp 1 * x ^ 4 := by
  rw [← mul_sub, abs_mul, damp, abs_of_pos (exp_pos _)]
  have h : exp (sin x ^ 2 / 2) ≤ exp 1 := exp_le_exp.mpr
    (by linarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)])
  exact (mul_le_mul h (cos_scalar x) (abs_nonneg _) (exp_pos _).le).trans_eq (by ring)

theorem cos_damped (a : Fin N → ℝ) (t : ℝ) :
    |(∏ i, cos (t * a i)) - gaussCF (∑ i, a i ^ 2) t| ≤
      (2 * exp 1 * (∑ i, a i ^ 4)) * t ^ 4 * exp (-(∑ i, sin (t * a i) ^ 2) / 2) := by
  have h := abs_prod_sub_prod univ (fun i => damp (t * a i) * cos (t * a i))
    (fun i => damp (t * a i) * exp (-(t * a i) ^ 2 / 2))
    (fun _ => damp_cos _) (fun _ => damp_gauss _)
  have g : ∏ i, exp (-(t * a i) ^ 2 / 2) = gaussCF (∑ i, a i ^ 2) t := by
    simp only [← exp_sum, mul_pow, ← sum_div, sum_neg_distrib, ← sum_mul, gaussCF,
      mul_comm (t ^ 2)]
  have e : ∏ i, damp (t * a i) = exp ((∑ i, sin (t * a i) ^ 2) / 2) := by
    simp only [damp, ← exp_sum, ← sum_div]
  rw [prod_mul_distrib, prod_mul_distrib, g, e, ← mul_sub, abs_mul,
    abs_of_pos (exp_pos _)] at h
  rw [neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm _ (exp _)]
  refine h.trans ((sum_le_sum (s := univ) (fun i _ => damp_diff (t * a i))).trans_eq ?_)
  simp only [mul_pow, ← mul_sum]
  ring

theorem exp_taylor_global (x : ℝ) : |exp x - 1 - x| ≤ x ^ 2 * exp |x| := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  rw [abs_of_nonneg (show 0 ≤ exp x - 1 - x by linarith [add_one_le_exp x])]
  calc
    _ ≤ x * (exp x - 1) := by linarith
    _ ≤ |x * (exp x - 1)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul, ← sq_abs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_le' _) (abs_nonneg _)

theorem gauss_taylor {p z : ℝ} (hp : 3 / 4 ≤ p) (hz : |z| ≤ 1 / 4) (t : ℝ) :
    |gaussCF (p - z) t - (gaussCF p t + z * t ^ 2 / 2 * gaussCF p t)| ≤
      z ^ 2 * t ^ 4 * exp (-t ^ 2 / 16) := by
  let x := z * t ^ 2 / 2
  have e : gaussCF (p - z) t - (gaussCF p t + z * t ^ 2 / 2 * gaussCF p t) =
      (exp x - 1 - x) * gaussCF p t := by
    unfold gaussCF x
    rw [show -((p-z) * t ^ 2) / 2 = z * t ^ 2 / 2 + -(p * t ^ 2) / 2 by ring, exp_add]
    ring
  rw [e, abs_mul, gaussCF, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_right (exp_taylor_global x) (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add]
  apply mul_le_mul _ _ (exp_pos _).le (by positivity)
  · unfold x
    nlinarith [show 0 ≤ z ^ 2 * t ^ 4 by positivity]
  · rw [exp_le_exp]
    unfold x
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [mul_le_mul_of_nonneg_right hz (sq_nonneg t),
      mul_le_mul_of_nonneg_right hp (sq_nonneg t), sq_nonneg t]

end
end Halfspace.Noise.Smoothing
