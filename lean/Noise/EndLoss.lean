import Noise.EndMask
import Noise.EndSplit
import Half.Moment

/-! A uniform strict loss for the normalized first absolute moment of a sparse sum. -/
namespace Halfspace.Noise
open Real Finset Filter MeasureTheory
noncomputable section
variable {n : ℕ} {d : ℝ}

def sparseCF (a : Fin n → ℝ) (d z : ℝ) :=
  ∏ i, (1 - d ^ 2 * (1 - cos (z * a i / d)))

private theorem factor_lb {u : ℝ} (hu : 0 ≤ u) (h : u ≤ 2 * d ^ 2) (hd : d ^ 2 ≤ 1 / 4) :
    exp (-((1 + 4 * d ^ 2) * u)) ≤ 1 - u := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have e : 1 ≤ (1 - u) * (1 + 4 * d ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hd hu]
  calc
    _ ≤ (1 - u) * ((1 + 4 * d ^ 2) * u + 1) := by
      nlinarith [mul_le_mul_of_nonneg_right e hu]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)

theorem sparseCF_lower (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 4) (z : ℝ) :
    exp (-z ^ 2 / 2) * (1 + endJ a d z - 2 * d ^ 2 * z ^ 2) ≤ sparseCF a d z := by
  let u (i : Fin n) := d ^ 2 * (1 - cos (z * a i / d))
  have e : ∑ i, u i = z ^ 2 / 2 - endJ a d z := by
    rw [endJ, eq_sub_iff_add_eq, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ i, z ^ 2 / 2 * a i ^ 2 := by
        refine sum_congr rfl fun i _ => ?_
        unfold u R4
        field_simp; ring
      _ = _ := by rw [← mul_sum, ha, mul_one]
  calc
    _ ≤ exp (-z ^ 2 / 2) * exp (endJ a d z - 2 * d ^ 2 * z ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (endJ a d z - 2*d^2*z^2)])
        (exp_pos _).le
    _ ≤ ∏ i, exp (-((1 + 4 * d ^ 2) * u i)) := by
      rw [← exp_add, ← exp_sum, exp_le_exp, sum_neg_distrib, ← mul_sum, e]
      nlinarith [mul_nonneg (sq_nonneg d) (endJ_nonneg a d z)]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => factor_lb ?_ ?_ hd'
      · exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (cos_le_one _))
      · rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (z * a i / d)]) (sq_nonneg _)

theorem sparse_moment (a : Fin n → ℝ) (hd : 0 < d) :
    IntegrableOn (fun z => (1 - sparseCF a d z) / z ^ 2) (Set.Ioi 0) ∧
    sparseMean a d abs / d = (2 / π) * ∫ z in Set.Ioi (0 : ℝ), (1 - sparseCF a d z) / z ^ 2 := by
  let b (I : Cube n) := d⁻¹ • maskVec a I
  let F (I : Cube n) (z : ℝ) := (1 - ∏ i, cos (z * b I i)) / z ^ 2
  have hi (I : Cube n) : IntegrableOn (F I) (Set.Ioi 0) := by
    simpa only [F, mul_zero, cos_zero, one_mul] using moment_integrable (b I) 0
  have e : (fun z => (1 - sparseCF a d z) / z ^ 2) =
      fun z => ∑ I, maskWeight d I * F I z := by
    funext z
    have h : sparseCF a d z = ∑ I, maskWeight d I * ∏ i, cos (z * b I i) := by
      have he := sparse_cos a d (z / d)
      simp only [sparseMean, end_ex_cos] at he
      simp only [sparseCF, show ∀ y : ℝ, z * y / d = z / d * y by intro; ring]
      rw [← he]
      refine sum_congr rfl fun I _ => congrArg (fun u => maskWeight d I * u) (prod_congr rfl fun i _ => ?_)
      simp only [b, Pi.smul_apply, smul_eq_mul]
      congr 1; ring
    simp only [F, ← mul_div_assoc, mul_sub, mul_one, ← sum_div, sum_sub_distrib, maskWeight_total, h]
  rw [e]
  refine ⟨integrable_finsetSum _ (fun I _ => (hi I).const_mul _), ?_⟩
  rw [integral_finsetSum _ (fun I _ => (hi I).const_mul _), mul_sum, sparseMean, sum_div]
  refine sum_congr rfl fun I _ => ?_
  rw [integral_const_mul]
  have h : Ex (fun x => |lin (maskVec a I) x|) / d = 2 / π * ∫ z in Set.Ioi (0 : ℝ), F I z := by
    have hh := moment_eq (b I) 0
    simp only [add_zero, mul_zero, cos_zero, one_mul] at hh
    change _ = 2 / π * ∫ z in Set.Ioi (0 : ℝ), (1 - ∏ i, cos (z * b I i)) / z ^ 2
    rw [← hh]
    simp only [b, lin_smul, abs_mul, abs_inv, abs_of_pos hd, Ex_mul_left]
    ring
  rw [mul_div_assoc, h]
  ring

def endSaving := 2 / π * (exp (-2) / 400)

theorem endSaving_pos : 0 < endSaving := by unfold endSaving; positivity

/-- Keep the linear correction on (1,2] and use a Gaussian throughout. -/
theorem sparse_loss (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 4) :
    sparseMean a d abs / d ≤ k0 + 2 * d ^ 2 * k0 - endSaving * endLoss a d := by
  obtain ⟨hi, he⟩ := sparse_moment a hd
  let c := exp (-2) / 400 * endLoss a d
  let B := Set.Ioc (1 : ℝ) 2
  have hB : B ⊆ Set.Ioi 0 := fun z hz => one_pos.trans hz.1
  have iB : IntegrableOn (B.indicator (fun _ => c)) (Set.Ioi (0 : ℝ)) :=
    ((integrableOn_const (s := B) (μ := volume) (C := c)
      (by simp [B])).integrable_indicator measurableSet_Ioc).integrableOn
  have iG := (gauss_integrable.integrableOn (s := Set.Ioi 0)).const_mul (2 * d ^ 2)
  have key := setIntegral_mono_on hi ((one_sub_gauss_integrable.add iG).sub iB)
    measurableSet_Ioi fun z hz => (by
      have hz0 : 0 < z := hz
      have h : B.indicator (fun _ => c) z * z ^ 2 ≤ exp (-z ^ 2 / 2) * endJ a d z := by
        by_cases h : z ∈ B
        · rw [Set.indicator_of_mem h]
          have h1 : 1 < z := h.1
          have h2 : z ≤ 2 := h.2
          have hc : 0 ≤ c := by unfold c; have := endLoss_pos ha hd; positivity
          calc
            _ ≤ c * 4 := by gcongr; nlinarith
            _ = exp (-2) * (1 / 100 * endLoss a d) := by unfold c; ring
            _ ≤ _ := mul_le_mul (exp_le_exp.mpr (by nlinarith)) (endJ_lower a hd h1.le)
              (mul_nonneg (by norm_num) (endLoss_pos ha hd).le) (exp_pos _).le
        · rw [Set.indicator_of_notMem h, zero_mul]
          exact mul_nonneg (exp_pos _).le (endJ_nonneg a d z)
      simp only [Pi.sub_apply, Pi.add_apply]
      rw [add_sub_assoc, ← sub_le_iff_le_add', ← sub_div, div_le_iff₀ (by positivity)]
      linarith only [h, sparseCF_lower a ha hd hd' z])
  have hk : (2 / π) * √(π / 2) = k0 := by rw [k0_eq_int, one_sub_gauss_int]
  rw [integral_sub' (one_sub_gauss_integrable.add iG) iB,
    integral_add' one_sub_gauss_integrable iG, integral_const_mul, gauss_int_Ioi, one_sub_gauss_int,
    setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hB,
    setIntegral_const, volume_real_Ioc_of_le (by norm_num : (1:ℝ) ≤ 2), smul_eq_mul] at key
  rw [he]
  refine (mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 / π)).trans_eq ?_
  unfold endSaving c
  rw [← hk]
  ring

end
end Halfspace.Noise
