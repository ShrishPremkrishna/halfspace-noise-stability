import Noise.EndEstimates

/-! Consequences of weighted concentration for translated tests and intervals. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ} {M c d C : ℝ}

theorem endMass_mono (a : Fin n → ℝ) {s t : ℝ} (h : s ≤ t) :
    endMass a s ≤ endMass a t := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans h⟩

/-- Delete a coefficient without changing either of the sample spaces. -/
theorem endMass_delete (a : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    endMass a t - a i ^ 2 ≤ endMass (Function.update a i 0) t := by
  rw [sub_le_iff_le_add, endMass, endMass, sum_filter, sum_filter,
    show a i ^ 2 = ∑ j, if j = i then a i ^ 2 else 0 by simp, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp only [Function.update_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      ite_self, ite_true, zero_add]
    split_ifs <;> first | exact le_rfl | exact sq_nonneg _
  · simp [h]

theorem end_tilted_test (a v : Fin n → ℝ) (y : ℝ) (hc : 0 < c)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hv : dot v v ≤ M)
    (hC : 0 ≤ C) (F : ℝ → ℝ) (hF : ∀ t, |F t| * (1 + |t| ^ 2) ≤ C) :
    Ex (fun x => |F ((lin a x - y) / c)| * exp |lin v x|) ≤
      C * (64 * exp (exp M * M / 2) * √(π / 2) * c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted_abs_cauchy a v y hc hm hv) hC)
  rw [← Ex_mul_left]
  refine Ex_mono fun x => ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hF _) (exp_pos _).le

theorem end_sparse_test (a : Fin n → ℝ) (y : ℝ) (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 2)
    (hc : 0 < c) (hm : 1 / 2 ≤ endMass a (2 * c))
    (hC : 0 ≤ C) (F : ℝ → ℝ) (hF : ∀ t, |F t| * (1 + |t| ^ 2) ≤ C) :
    sparseMean a d (fun x => |F ((x - y) / c)|) ≤ C * (32 * √(π / 2) * (c / d)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse_cauchy a y hd hd' hc hm) hC)
  rw [sparseMean, sparseMean, mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [mul_left_comm C, ← Ex_mul_left _ C]
  refine mul_le_mul_of_nonneg_left (Ex_mono fun x => ?_) (maskWeight_nonneg (d := d) (by linarith) I)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  exact hF _

theorem end_tilted_interval (a v : Fin n → ℝ) (y : ℝ) (hc : 0 < c)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hv : dot v v ≤ M) :
    Ex (fun x => if |lin a x - y| ≤ c then exp |lin v x| else 0) ≤
      2 * (64 * exp (exp M * M / 2) * √(π / 2) * c) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted_abs_cauchy a v y hc hm hv) zero_le_two)
  rw [← Ex_mul_left]
  refine Ex_mono fun x => ?_
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  split_ifs with h
  · rw [abs_div, abs_of_pos hc, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by
      linarith [pow_le_one₀ (div_nonneg (abs_nonneg _) hc.le) ((div_le_one hc).mpr h) (n := 2)])
      (exp_pos _).le
  · rw [zero_mul]; positivity

theorem end_sparse_interval (a : Fin n → ℝ) (y : ℝ) (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 2)
    (hc : 0 < c) (hm : 1 / 2 ≤ endMass a (2 * c)) :
    sparseMean a d (fun x => if |x - y| ≤ c then 1 else 0) ≤ 2 * (32 * √(π / 2) * (c / d)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse_cauchy a y hd hd' hc hm) zero_le_two)
  rw [sparseMean, sparseMean, mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [mul_left_comm 2, ← Ex_mul_left _ 2]
  refine mul_le_mul_of_nonneg_left (Ex_mono fun x => ?_) (maskWeight_nonneg (d := d) (by linarith) I)
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  split_ifs with h
  · rw [abs_div, abs_of_pos hc, one_mul]
    linarith [pow_le_one₀ (div_nonneg (abs_nonneg _) hc.le) ((div_le_one hc).mpr h) (n := 2)]
  · rw [zero_mul]; norm_num

end
end Halfspace.Noise
