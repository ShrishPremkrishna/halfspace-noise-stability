import Noise.EndSpec

/-! Bernoulli masks for independent flips and the exact sparse characteristic function. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

theorem maskWeight_nonneg {d : ℝ} (hd : d ^ 2 ≤ 1) (I : Cube n) :
    0 ≤ maskWeight d I := by
  refine prod_nonneg fun i _ => ?_
  split
  · exact sq_nonneg _
  · exact sub_nonneg.mpr hd

theorem maskWeight_prod (d : ℝ) (F : Fin n → Bool → ℝ) :
    (∑ I : Cube n, maskWeight d I * ∏ i, F i (I i)) =
      ∏ i, (d ^ 2 * F i true + (1 - d ^ 2) * F i false) := by
  let g (i : Fin n) (b : Bool) := (if b then d ^ 2 else 1 - d ^ 2) * F i b
  have h := prod_univ_sum (fun _ : Fin n => (univ : Finset Bool)) g
  rw [Fintype.piFinset_univ] at h
  simp only [maskWeight, ← prod_mul_distrib]
  change (∑ I : Cube n, ∏ i, g i (I i)) = _
  rw [← h]
  simp [g]

theorem maskWeight_total (n : ℕ) (d : ℝ) : ∑ I : Cube n, maskWeight d I = 1 := by
  simpa using maskWeight_prod d (fun (_ : Fin n) _ => 1)

theorem end_ex_cos (a : Fin n → ℝ) (t : ℝ) :
    Ex (fun x => cos (t * lin a x)) = ∏ i, cos (t * a i) := by
  simpa only [add_zero, lin_smul, cos_zero, one_mul, Pi.smul_apply, smul_eq_mul]
    using Ex_cos (t • a) 0

theorem sparse_cos (a : Fin n → ℝ) (d t : ℝ) :
    sparseMean a d (fun x => cos (t * x)) = ∏ i, (1 - d ^ 2 * (1 - cos (t * a i))) := by
  simp only [sparseMean, end_ex_cos, maskVec]
  rw [maskWeight_prod d (fun i b => cos (t * (if b then a i else 0)))]
  refine prod_congr rfl fun i _ => ?_
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, cos_zero]
  ring

theorem R4_lower (y : ℝ) : 1 / 100 * min (y ^ 2) (y ^ 4) ≤ R4 y := by
  unfold R4
  rcases le_or_gt (y ^ 2) 16 with h | h
  · nlinarith [cos_lower6 y, min_le_right (y ^ 2) (y ^ 4),
      mul_le_mul_of_nonneg_right h (show 0 ≤ y ^ 4 by positivity), sq_nonneg (y ^ 2)]
  · linarith [neg_one_le_cos y, min_le_left (y ^ 2) (y ^ 4)]

theorem R4_nonneg (y : ℝ) : 0 ≤ R4 y := by
  unfold R4
  linarith [one_sub_sq_div_two_le_cos (x := y)]

theorem endJ_nonneg (a : Fin n → ℝ) (d z : ℝ) : 0 ≤ endJ a d z :=
  mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => R4_nonneg _)

theorem endJ_lower (a : Fin n → ℝ) {d z : ℝ} (hd : 0 < d) (hz : 1 ≤ z) :
    1 / 100 * endLoss a d ≤ endJ a d z := by
  rw [endJ, endLoss, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc
    _ ≤ d ^ 2 * (1 / 100 * min ((z * a i / d) ^ 2) ((z * a i / d) ^ 4)) := by
      conv_rhs => rw [← mul_assoc (d ^ 2), mul_min_of_nonneg _ _ (by positivity)]
      apply le_min
      · calc
          _ ≤ 1 / 100 * (a i ^ 2 * 1) := by
            gcongr; exact min_le_left _ _
          _ ≤ 1 / 100 * (a i ^ 2 * z ^ 2) := by gcongr; exact one_le_pow₀ hz
          _ = _ := by field_simp
      · calc
          _ ≤ 1 / 100 * (a i ^ 2 * (a i ^ 2 / d ^ 2)) := by
            gcongr; exact min_le_right _ _
          _ ≤ (1 / 100 * (a i ^ 2 * (a i ^ 2 / d ^ 2))) * z ^ 4 :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)
          _ = _ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (R4_lower _) (sq_nonneg _)

end
end Halfspace.Noise
