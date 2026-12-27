import Noise.EndLoss
import Noise.EndDamping

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section

variable {N : ℕ} {d : ℝ}

theorem R4_upper (x : ℝ) : R4 x ≤ x ^ 4 := by
  have h := le_of_deriv_nonneg (f := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t)
    (f' := fun t => sin t - (t - t ^ 3 / 6)) (b := |x|)
    (fun t => by
      have ht := (((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        ((hasDerivAt_pow 4 t).div_const 24)
      refine (ht.sub (hasDerivAt_cos t)).congr_deriv ?_
      norm_num; ring) (by simp)
    (fun t ht _ => by
      rcases ht.eq_or_lt with e|e
      · simp [← e]
      linarith [sin_gt_sub_cube e]) |x| (abs_nonneg x) le_rfl
  rw [cos_abs, sq_abs, Even.pow_abs (by decide : Even 4) x] at h
  unfold R4
  linarith [show 0 ≤ x ^ 4 by positivity]

theorem endJ_upper (a : Fin N → ℝ) (hd : 0 < d) (z : ℝ) :
    endJ a d z ≤ endLoss a d * (z ^ 2 + z ^ 4) := by
  rw [endJ, endLoss, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases min_choice 1 (a i ^ 2 / d ^ 2) with h | h <;> rw [h]
  · have hu : R4 (z*a i/d) ≤ (z*a i/d)^2 := by
      unfold R4; linarith [cos_le_one (z*a i/d), sq_nonneg (z*a i/d)]
    refine (mul_le_mul_of_nonneg_left hu (sq_nonneg d)).trans ?_
    rw [show d ^ 2 * (z*a i/d)^2 = a i ^ 2 * z ^ 2 by field_simp, mul_one]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
  · refine (mul_le_mul_of_nonneg_left (R4_upper _) (sq_nonneg d)).trans ?_
    rw [show d ^ 2 * (z*a i/d)^4 = a i ^ 2 * (a i ^ 2 / d ^ 2) * z ^ 4 by field_simp]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem bern_lower {u : ℝ} (_h0 : 0 ≤ u) (h1 : u ≤ 1/2) :
    exp (-u - 2*u^2) ≤ 1 - u := by
  rw [show -u - 2*u^2 = -(u+2*u^2) by ring, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)]

def bern (d z x : ℝ) := d ^ 2 * (1 - cos (z*x/d))

theorem bern_sum (a : Fin N → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hd : 0 < d) (z : ℝ) :
    ∑ i, bern d z (a i) = z ^ 2 / 2 - endJ a d z := by
  rw [endJ, eq_sub_iff_add_eq, mul_sum, ← sum_add_distrib]
  calc
    _ = ∑ i, z ^ 2 / 2 * a i ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      unfold bern R4
      field_simp; ring
    _ = _ := by rw [← mul_sum, ha, mul_one]

theorem bern_sq (a : Fin N → ℝ) (hd : 0 < d) (z : ℝ) :
    2 * ∑ i, bern d z (a i) ^ 2 ≤ (∑ i, a i ^ 4) * z ^ 4 := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  have h : 0 ≤ bern d z (a i) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cos_le_one _))
  have h' : bern d z (a i) ≤ (z * a i) ^ 2 / 2 := by
    unfold bern
    refine (mul_le_mul_of_nonneg_left (sub_le_comm.mp (one_sub_sq_div_two_le_cos (x := z*a i/d)))
      (sq_nonneg d)).trans_eq ?_
    field_simp
  nlinarith only [pow_le_pow_left₀ h h' 2, sq_nonneg ((z * a i) ^ 2)]

theorem bern_range (a : Fin N → ℝ) (hd : d ^ 2 ≤ 1/4) (z : ℝ) :
    exp (-(∑ i, bern d z (a i)) - 2 * ∑ i, bern d z (a i) ^ 2) ≤ sparseCF a d z ∧
    sparseCF a d z ≤ exp (-(∑ i, bern d z (a i))) := by
  have h (i : Fin N) : 0 ≤ bern d z (a i) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cos_le_one _))
  have h' (i : Fin N) : bern d z (a i) ≤ 1 / 2 := by
    unfold bern
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (z*a i/d)) (sq_nonneg d)]
  constructor
  · rw [← sum_neg_distrib, mul_sum, ← sum_sub_distrib, exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => bern_lower (h i) (h' i))
  · rw [← sum_neg_distrib, exp_sum]
    change (∏ i, (1 - bern d z (a i))) ≤ _
    exact prod_le_prod₀ (fun i _ => by linarith [h' i])
      fun i _ => by linarith [add_one_le_exp (-bern d z (a i))]

theorem product_remainder (a : Fin N → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1/4) (z : ℝ) :
    |sparseCF a d z - exp (-z ^ 2 / 2) - exp (-z ^ 2 / 2) * endJ a d z| ≤
      exp (-(∑ i, bern d z (a i))) *
        ((∑ i, a i ^ 4) * z ^ 4 + (endLoss a d * (z ^ 2 + z ^ 4)) ^ 2) := by
  let J := endJ a d z
  let U := ∑ i, bern d z (a i)
  let V := 2 * ∑ i, bern d z (a i) ^ 2
  have h1 : exp (-U) * (1 - V) ≤ sparseCF a d z := by
    refine le_trans ?_ (bern_range a hd' z).1
    change _ ≤ exp (-U - V)
    rw [sub_eq_add_neg (-U), exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-V)]) (exp_pos _).le
  have h2 : exp (-z^2/2) * (1+J) ≤ exp (-U) := by
    have e : -U = -z^2/2 + J := by unfold U J; rw [bern_sum a ha hd]; ring
    rw [e, exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp J]) (exp_pos _).le
  have h3 : exp (-U) * (1 - J^2) ≤ exp (-z^2/2) * (1+J) := by
    have e : -z^2/2 = -U + -J := by unfold U J; rw [bern_sum a ha hd]; ring
    rw [e, exp_add, mul_assoc, show 1 - J^2 = (1 - J)*(1+J) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-J)])
      (add_nonneg zero_le_one (endJ_nonneg a d z))) (exp_pos _).le
  have hv : 0 ≤ V := by unfold V; positivity
  refine le_trans (b := exp (-U) * (V + J^2)) ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (bern_sq a hd z) (pow_le_pow_left₀ (endJ_nonneg a d z) (endJ_upper a hd z) 2))
    (exp_pos _).le)
  have hp : sparseCF a d z ≤ exp (-U) := (bern_range a hd' z).2
  change |sparseCF a d z - _ - _ * J| ≤ _
  rw [abs_le]
  constructor
  · linarith only [h1,h2,mul_nonneg (exp_pos (-U)).le (sq_nonneg J)]
  · linarith only [hp,h3,mul_nonneg (exp_pos (-U)).le hv]
end
end Halfspace.Noise.Smoothing
