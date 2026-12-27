import Noise.SmoothTransfer

/-! Conditional comparison including masks with large variance. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {N : ℕ} {b d : ℝ}

def transferError (u : Fin N → ℝ) (b d : ℝ) (I : Cube N) (v : ℝ) :=
  conditional u I b v - (F b (1 - d ^ 2) 0 v -
    (q u I - d ^ 2) / (2 * (1 - d ^ 2)) * F b (1 - d ^ 2) 2 v)

def weight4 (t : ℝ) := t ^ 4 * exp (-t ^ 2 / 16)

theorem weight4_int : IntegrableOn weight4 (Set.Ioi 0) := by
  have e : weight4 = fun t : ℝ => t ^ 4 * exp (-(1 / 8 / 2) * t ^ 2) := by
    funext t; unfold weight4; ring_nf
  rw [e]
  exact gm_int (by norm_num) 4

theorem weight4_nn (t : ℝ) : 0 ≤ weight4 t := by unfold weight4; positivity

theorem transfer_small :
    ∃ C : ℝ, 0 < C ∧ ∀ {N} (u : Fin N → ℝ), (∑ i, u i ^ 2) = 1 →
      ∀ b d : ℝ, 0 < b → d ^ 2 ≤ 1 / 16 → 5 / 8 ≤ endMass u (2 * b) →
      ∀ I : Cube N, q u I ≤ 1 / 8 → ∀ v,
        |transferError u b d I v| ≤
          C * ((∑ i, u i ^ 4) + (q u I - d ^ 2) ^ 2) * (b + |v|) := by
  obtain ⟨A, ha, a⟩ := slice_loss
  let J := ∫ t in Set.Ioi (0 : ℝ), weight4 t
  have hj : 0 ≤ J := integral_nonneg weight4_nn
  refine ⟨1 / π * A * (2 * exp 1) * J + 1, by positivity,
    fun {N} u hu b d hb hd hm I hq v => ?_⟩
  let B := ∑ i, u i ^ 4
  let z := q u I - d ^ 2
  let p := 1 - d ^ 2
  let f (t : ℝ) := cf (unflipped u I) t - linCF p z t
  have hi : IntegrableOn (fun t => spec b v t * f t) (Set.Ioi 0) :=
    (spec_band hb v).test hb (by unfold f cf linCF gaussCF; fun_prop)
  have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  have h (t : ℝ) : |spec b v t * f t| ≤
      (A * (b + |v|) * (2 * exp 1 * B + z ^ 2)) * weight4 t := by
    by_cases h : 1 / 50 < b * |t|
    · rw [spec_support hb _ _ h, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (weight4_nn t)
    rw [abs_mul, mul_assoc (A * _)]
    exact mul_le_mul ((cosine_le (slice_int hb v) t).trans (a b hb v).2)
      (transfer_bound u hu I hq hd hm (le_of_not_gt h)) (abs_nonneg _) (by positivity)
  have hp : 0 < 1 - d ^ 2 := by linarith
  rw [transferError, transfer_eq u I hb hp, abs_mul, abs_of_pos (by positivity : 0 < 1 / π)]
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (integral_mono hi.abs (weight4_int.const_mul _) h)) (by positivity : 0 ≤ 1 / π)).trans ?_
  rw [integral_const_mul]
  have he : 1 ≤ 2 * exp 1 := by linarith [add_one_le_exp 1]
  have he' : 2 * exp 1 * B + z ^ 2 ≤ 2 * exp 1 * (B + z ^ 2) := by
    rw [mul_add]; exact add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) he)
  change 1 / π * (A * (b + |v|) * (2 * exp 1 * B + z ^ 2) * J) ≤
    (1 / π * A * (2 * exp 1) * J + 1) * (B + z ^ 2) * (b + |v|)
  calc
    _ ≤ 1 / π * (A * (b + |v|) * (2 * exp 1 * (B + z ^ 2)) * J) := by gcongr
    _ = 1 / π * A * (2 * exp 1) * J * (B + z ^ 2) * (b + |v|) := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right zero_le_one

theorem transfer_large :
    ∃ C : ℝ, 0 < C ∧ ∀ {N} (u : Fin N → ℝ), (∑ i, u i ^ 2) = 1 →
      ∀ b d : ℝ, d ^ 2 ≤ 1 / 16 →
      ∀ I : Cube N, 1 / 8 < q u I → ∀ v,
        |transferError u b d I v| ≤ C * (q u I - d ^ 2) ^ 2 := by
  obtain ⟨A, ha, h⟩ := variance_formulas.bound
  refine ⟨256 * (M ^ 2 + A), by positivity, fun {N} u hu b d hd I hq v => ?_⟩
  have h₁ : |conditional u I b v| ≤ M ^ 2 := by
    refine (abs_Ex_le _).trans ?_
    exact (Ex_mono (fun x => pair_bound b (lin (unflipped u I) x) v)).trans_eq (Ex_const _)
  have h₂ : |(q u I - d ^ 2) / (2 * (1 - d ^ 2))| ≤ 1 := by
    rw [abs_div, abs_of_pos (show 0 < 2 * (1 - d ^ 2) by linarith), div_le_one (by linarith),
      abs_le]
    constructor <;> linarith [(q_bounds u hu I).2]
  have h₃ : 1 ≤ 256 * (q u I - d ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (q u I - d ^ 2 - 1 / 16)]
  rw [transferError]
  refine le_trans (b := M ^ 2 + A) ((abs_sub _ _).trans (add_le_add h₁ ((abs_sub _ _).trans ?_))) ?_
  · rw [abs_mul]
    exact (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) h₂)).trans (h _ _ _)
  · rw [mul_comm 256, mul_assoc]
    exact le_mul_of_one_le_right (by positivity) h₃

theorem transfer_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {N} (u : Fin N → ℝ), (∑ i, u i ^ 2) = 1 →
      ∀ b d : ℝ, 0 < b → d ^ 2 ≤ 1 / 16 → 5 / 8 ≤ endMass u (2 * b) →
      ∀ (I : Cube N) v, |transferError u b d I v| ≤
        C * ((∑ i, u i ^ 4) * (b + |v|) + (q u I - d ^ 2) ^ 2 * (1 + (b + |v|))) := by
  obtain ⟨A, ha, a⟩ := transfer_small
  obtain ⟨B, hb, b⟩ := transfer_large
  refine ⟨max A B, ha.trans_le (le_max_left _ _), fun {N} u hu r d hr hd hm I v => ?_⟩
  rcases le_or_gt (q u I) (1 / 8) with h | h
  · refine (a u hu r d hr hd hm I h v).trans ?_
    rw [mul_assoc, add_mul]
    gcongr ?_ * (_ + _ * ?_)
    · exact le_max_left _ _
    · exact le_add_of_nonneg_left zero_le_one
  · refine (b u hu r d hd I h v).trans ?_
    apply mul_le_mul (le_max_right _ _) _ (sq_nonneg _) (by positivity)
    exact le_add_of_nonneg_of_le (by positivity)
      (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity)))

end
end Halfspace.Noise.Smoothing
