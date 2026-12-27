import Noise.SteinTrapezoid

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

/-- The corrected normal comparison (2.1). In particular, the error does not
depend on the global Lipschitz constant of the test. -/
theorem stein_corrected : SteinCorrected := by
  intro n u m hu hm hmax q L M h
  have hM := h.hM
  let B := ∑ i, u i ^ 4
  have hB : 0 ≤ B := by unfold B; positivity
  let c := Ex (fun x => d3 (stein q) (lin u x))
  have hc := sum_stein_edges hu h.hL h.lip c (fun i => 4 * (20 * M) * |u i| ^ 4)
    (fun i => corrected_difference u i h.sol_diff h.sol_diff' h.sol_diff'' (by positivity) h.third_lip)
  have he : (∑ i, |u i| * (4 * (20 * M) * |u i| ^ 4)) ≤ 80 * M * m * B := by
    unfold B
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ ≤ m * (4 * (20 * M) * |u i| ^ 4) := by gcongr; exact hmax i
      _ = _ := by rw [show |u i| ^ 4 = u i ^ 4 by simpa using (Even.pow_abs (by decide : Even 4) (u i))]
                  ring
  have hsum : (∑ i, |u i| ^ 3) ≤ m := by
    calc
      _ ≤ ∑ i, m * u i ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [pow_succ, sq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hu, mul_one]
  have hcomp : |c - Eg (d3 (stein q))| ≤ 30 * (20 * M) * m :=
    (stein_comparison n u hu _ _ (by positivity) h.third_lip).trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))
  rw [h.hermite]
  let a := Ex (fun x => q (lin u x)) - Eg q
  change |a + B / 12 * (-4 * Eg (d3 (stein q)))| ≤ 10 ^ 5 * M * m * B
  calc
    _ = |(a - B / 3 * c) + B / 3 * (c - Eg (d3 (stein q)))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 80 * M * m * B + B / 3 * (30 * (20 * M) * m) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ B / 3)]
      exact add_le_add (hc.trans he) (mul_le_mul_of_nonneg_left hcomp (by positivity))
    _ ≤ _ := by linarith [show 0 ≤ M * m * B by positivity]

end
end Halfspace.Noise
