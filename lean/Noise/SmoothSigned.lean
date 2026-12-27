import Noise.SmoothAverage

/-! Fourier transform of the signed measure weighted by q - d². The
deletion costs at most a factor two on the small-d range. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {N : ℕ} {b d t : ℝ}

def signedCF (u : Fin N → ℝ) (d t : ℝ) :=
  ∑ I, maskWeight d I * ((q u I - d ^ 2) * cf (maskVec u I) t)

def deleted (u : Fin N → ℝ) (d t : ℝ) (i : Fin N) :=
  ∏ j ∈ univ.erase i, (1 - d ^ 2 * (1 - cos (t * u j)))

theorem signed_bit (u : Fin N → ℝ) (d t : ℝ) (i : Fin N) :
    (∑ I, maskWeight d I * (centered d (I i) * cf (maskVec u I) t)) =
      d ^ 2 * (1 - d ^ 2) * (cos (t * u i) - 1) * deleted u d t i := by
  have h := centered_product d i (fun j b => cos (t * (if b then u j else 0)))
  simp only [cf, maskVec, ite_true, Bool.false_eq_true, ite_false, mul_zero, cos_zero,
    mul_one] at h ⊢
  rw [h]
  apply congrArg (fun x => d ^ 2 * (1 - d ^ 2) * (cos (t * u i) - 1) * x)
  exact prod_congr rfl fun _ _ => by ring

theorem signed_formula (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) (d t : ℝ) :
    signedCF u d t = ∑ i, u i ^ 2 *
      (d ^ 2 * (1 - d ^ 2) * (cos (t * u i) - 1) * deleted u d t i) := by
  have h (I : Cube N) : maskWeight d I * ((q u I - d ^ 2) * cf (maskVec u I) t) =
      ∑ i, u i ^ 2 * (maskWeight d I * (centered d (I i) * cf (maskVec u I) t)) := by
    rw [q_center u hu, sum_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [signedCF, h]
  rw [sum_comm]
  simp only [← mul_sum, signed_bit]

theorem deleted_bound (u : Fin N → ℝ) (hd : d ^ 2 ≤ 1 / 4)
    (hm : 1 / 2 ≤ endMass u (2 * b)) (ht : b * |t| ≤ 1 / 50) (i : Fin N) :
    |deleted u d t i| ≤ 2 * exp (-(d ^ 2 * t ^ 2 / 16)) := by
  have he (j : Fin N) : 1 / 2 ≤ 1 - d ^ 2 * (1 - cos (t * u j)) := by
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (t * u j)) (sq_nonneg d)]
  have hn : 0 ≤ deleted u d t i :=
    prod_nonneg fun j _ => le_trans (by norm_num) (he j)
  have h := sparse_damping u d 0 (u := t) (by linarith) hm (by linarith)
  simp only [sub_zero, mul_comm _ t, sparse_cos] at h
  rw [← mul_prod_erase univ (fun j => 1 - d ^ 2 * (1 - cos (t * u j)))
    (mem_univ i)] at h
  rw [abs_of_nonneg hn]
  change (1 - d ^ 2 * (1 - cos (t * u i))) * deleted u d t i ≤ _ at h
  linarith [mul_le_mul_of_nonneg_right (he i) hn]

theorem signed_bound (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (hd : d ^ 2 ≤ 1 / 4) (hm : 1 / 2 ≤ endMass u (2 * b)) (ht : b * |t| ≤ 1 / 50) :
    |signedCF u d t| ≤ d ^ 2 * (∑ i, u i ^ 4) * t ^ 2 * exp (-(d ^ 2 * t ^ 2 / 16)) := by
  rw [signed_formula u hu, mul_sum, sum_mul, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg d) (by linarith : 0 ≤ 1 - d ^ 2)),
    abs_sub_comm (cos _)]
  have h : d ^ 2 * (1 - d ^ 2) ≤ d ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))
  calc
    _ ≤ u i ^ 2 * (d ^ 2 * ((t * u i) ^ 2 / 2) * (2 * exp (-(d ^ 2 * t ^ 2 / 16)))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul h (one_sub_cos_le _) (abs_nonneg _) (sq_nonneg _))
        (deleted_bound u hd hm ht i) (abs_nonneg _) (by positivity)
    _ = _ := by ring

end
end Halfspace.Noise.Smoothing
