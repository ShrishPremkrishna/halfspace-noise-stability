import Noise.EndSpec

/-! A compact-frequency test dominating an entire Cauchy tail. Averaging
triangles removes the zeros of the squared sinc, so no partition into
translated intervals is needed. -/
namespace Halfspace.Noise
open Real Finset MeasureTheory Filter
noncomputable section

def endBump (x : ℝ) := ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 * cos (t * x)

theorem endBump_zero : endBump 0 = 1 / 3 := by
  have h (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u => -((1 - u) ^ 3) / 3) ((1 - t) ^ 2) t := by
    refine ((((hasDerivAt_id' t).const_sub 1).pow 3).neg.div_const 3).congr_deriv ?_
    norm_num
  simp only [endBump, mul_zero, cos_zero, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

theorem endBump_eq (x : ℝ) (hx : x ≠ 0) :
    endBump x = 2 * (x - sin x) / x ^ 3 := by
  let P (t : ℝ) := (1-t)^2 * sin (t*x) / x - 2 * (1-t) * cos (t*x) / x^2 - 2 * sin (t*x) / x^3
  have h (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt P ((1-t)^2 * cos (t*x)) t := by
    have ha := (hasDerivAt_id' t).const_sub 1
    have hb := (hasDerivAt_id' t).mul_const x
    refine (((((ha.pow 2).mul hb.sin).div_const x).sub
      (((ha.const_mul 2).mul hb.cos).div_const (x^2))).sub
      ((hb.sin.const_mul 2).div_const (x^3))).congr_deriv ?_
    norm_num
    field_simp; ring
  rw [endBump, intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [P, sub_self, one_mul, zero_mul, sin_zero, cos_zero, sub_zero]
  field_simp; ring

theorem endBump_lower (x : ℝ) : 1 / (1 + |x| ^ 2) ≤ 4 * endBump (x / 2) := by
  have e : endBump (x / 2) = endBump (|x| / 2) := by
    rcases abs_choice x with h | h <;> rw [h]
    simp only [endBump, neg_div, mul_neg, cos_neg]
  rw [e]
  let y := |x| / 2
  have hy : 0 ≤ y := by unfold y; positivity
  have hx : |x| = 2 * y := by unfold y; ring
  change _ ≤ 4 * endBump y
  rw [hx]
  rcases hy.eq_or_lt with h | h
  · rw [← h, endBump_zero]; norm_num
  rw [endBump_eq y h.ne']
  rcases le_or_gt y 2 with h2 | h2
  · have h3 : y ^ 3 / 8 ≤ y - sin y := by
      nlinarith [sin_upper hy, mul_le_mul_of_nonneg_left
        (show y ^ 2 ≤ 4 by nlinarith) (pow_nonneg hy 3), pow_nonneg hy 3]
    refine (div_le_self (by norm_num : (0:ℝ) ≤ 1) (le_add_of_nonneg_right (sq_nonneg _))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc 4, div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : y / 2 ≤ y - sin y := by linarith [sin_le_one y]
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg y), pow_nonneg hy 3]

private theorem gauss_segment {b : ℝ} (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, exp (-((1 / b) ^ 2 / 2) * t ^ 2)) ≤ √(π / 2) * b := by
  have h := gm0 (show 0 < (1 / b) ^ 2 by positivity)
  rw [sqrt_sq (by positivity), div_mul_eq_mul_div, one_mul, div_eq_iff hb.ne'] at h
  rw [intervalIntegral.integral_of_le zero_le_one, ← h]
  have hi := gm_int (show 0 < (1 / b) ^ 2 by positivity) 0
  simp only [pow_zero, one_mul] at hi
  refine setIntegral_mono_set hi ?_ (Eventually.of_forall (Set.Ioc_subset_Ioi_self))
  exact Eventually.of_forall fun t => show 0 ≤ exp (-((1/b)^2/2) * t^2) from (exp_pos _).le

theorem end_concentration {ι : Type*} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) {A b : ℝ} (ha : 0 ≤ A) (hb : 0 < b)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ i, w i * cos (t * (X i / 2)) ≤
      A * exp (-((1 / b) ^ 2 / 2) * t ^ 2)) :
    ∑ i, w i / (1 + |X i| ^ 2) ≤ 4 * (A * (√(π / 2) * b)) := by
  let F (i : ι) (t : ℝ) := w i * ((1 - t) ^ 2 * cos (t * (X i / 2)))
  have hc (i : ι) : Continuous (F i) := by unfold F; fun_prop
  calc
    _ ≤ 4 * ∑ i, w i * endBump (X i / 2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have h' := mul_le_mul_of_nonneg_left (endBump_lower (X i)) (hw i)
      rw [← mul_div_assoc, mul_one, mul_left_comm (w i)] at h'
      exact h'
    _ = 4 * ∫ t in (0 : ℝ)..1, ∑ i, F i t := by
      rw [intervalIntegral.integral_finsetSum fun i _ => (hc i).intervalIntegrable _ _]
      simp only [F, endBump, intervalIntegral.integral_const_mul]
    _ ≤ 4 * ∫ t in (0 : ℝ)..1, A * exp (-((1 / b) ^ 2 / 2) * t ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by unfold F; fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
      simp only [F, mul_left_comm (w _) ((1 - t) ^ 2), ← mul_sum]
      refine (mul_le_mul_of_nonneg_left (h t ht) (sq_nonneg _)).trans ?_
      exact mul_le_of_le_one_left (by positivity) (by nlinarith [ht.1, ht.2])
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gauss_segment hb) ha) (by norm_num)

end
end Halfspace.Noise
