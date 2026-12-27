import Noise.RoundSep
import Half.LatInt

/-! Small-coordinate frequency bands, by Jensen's inequality with weights restricted to small entries. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology MeasureTheory
variable {N : ℕ} {a : Fin N → ℝ} {b c : ℝ}

theorem band (hm : 1 / 2 ≤ endMass a (2 * b)) (hc : 0 < c) (T : ℝ) {l : ℝ} (hl : 0 ≤ l) :
    ∫ t in T..T + l, exp (-c * D a t ^ 2) ≤ √(π / (c / 2)) * (1 + l * (2 * b)) := by
  let I := univ.filter fun i => |a i| ≤ 2 * b
  let S := endMass a (2 * b)
  have hS : 0 < S := by unfold S; linarith
  let w := fun i => a i ^ 2 / S
  have hw : ∑ i ∈ I, w i = 1 := by
    unfold w
    rw [← sum_div]
    exact div_self hS.ne'
  have hw0 (i) : 0 ≤ w i := by unfold w; positivity
  have hpt (t : ℝ) : exp (-c * D a t ^ 2) ≤
      ∑ i ∈ I, w i * exp (-(c * S) * dpi (t * a i) ^ 2 / a i ^ 2) := by
    have h := convexOn_exp.map_sum_le (t := I) (w := w)
      (p := fun i => -(c * S) * dpi (t * a i) ^ 2 / a i ^ 2)
      (fun i _ => hw0 i) hw (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    refine le_trans (exp_le_exp.mpr ?_) h
    rw [D_sq_eq]
    calc
      _ ≤ -c * ∑ i ∈ I, dpi (t * a i) ^ 2 :=
        mul_le_mul_of_nonpos_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          sq_nonneg _) (by linarith)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rcases eq_or_ne (a i) 0 with h0 | h0
        · simp [h0, dpi]
        · unfold w; field_simp
  have hcont (i) : Continuous fun t => w i * exp (-(c * S) * dpi (t * a i) ^ 2 / a i ^ 2) := by
    have := continuous_dpi; fun_prop
  calc
    _ ≤ ∫ t in T..T+l, ∑ i ∈ I, w i * exp (-(c * S) * dpi (t * a i) ^ 2 / a i ^ 2) :=
      intervalIntegral.integral_mono_on (by linarith) ((exp_D_cont a c).intervalIntegrable _ _)
        ((continuous_finsetSum _ fun i _ => hcont i).intervalIntegrable _ _) fun t _ => hpt t
    _ = ∑ i ∈ I, w i * ∫ t in T..T+l, exp (-(c * S) * dpi (t * a i) ^ 2 / a i ^ 2) := by
      rw [intervalIntegral.integral_finsetSum fun i _ => (hcont i).intervalIntegrable _ _]
      exact sum_congr rfl fun i _ => intervalIntegral.integral_const_mul _ _
    _ ≤ ∑ i ∈ I, w i * (√(π / (c / 2)) * (1 + l * (2 * b))) := by
      refine sum_le_sum fun i hi => ?_
      rcases eq_or_ne (a i) 0 with h | h
      · simp [w,h]
      refine mul_le_mul_of_nonneg_left ((int_dpi h (mul_pos hc hS) T hl).trans ?_) (hw0 i)
      have hi' := (mem_filter.mp hi).2
      have hcs : c / 2 ≤ c * S := by unfold S; nlinarith
      gcongr
    _ = _ := by rw [← sum_mul, hw, one_mul]

theorem band_tail (hb : 0 < b) (hm : 1 / 2 ≤ endMass a (2 * b))
    (hc : 0 < c) {T : ℝ} (hT : 0 < T) :
    ∫ t in Set.Ioi T, exp (-c * D a t ^ 2) / t ^ 2 ≤
      √(π / (c / 2)) * (1 / T ^ 2 + 2 * (2 * b) / T) := by
  refine int_div_sq_le (exp_D_cont a c) (fun t => ?_) hT (sqrt_nonneg _) (by positivity)
    (fun l hl => band hm hc T hl)
  rw [abs_of_pos (exp_pos _), exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

theorem period_band {k w : Fin N → ℝ} {ρ R U : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (ha : a = ρ • (k + w)) (hw : dot w w ≤ R ^ 2) (hm : 1 / 2 ≤ endMass a (2 * b))
    (hU : b / ρ ≤ U) (hN : √(dot k k) * ρ ≤ 2) (hc : 0 < c) :
    √(dot k k) * (∫ u in (0)..π, exp (-c * D k u ^ 2)) ≤
      2 * (exp (c * (π * R) ^ 2) * (√(π / (c / 2 / 2)) * (1 + 2 * π * U))) := by
  let F := fun t => exp (-(c / 2) * D a t ^ 2)
  have hf : Continuous F := exp_D_cont _ _
  have he (u : ℝ) (hu : u ∈ Set.Icc 0 π) :
      exp (-c * D k u ^ 2) ≤ exp (c * (π * R) ^ 2) * F (u * ρ⁻¹) := by
    have hd : D a (u * ρ⁻¹) ≤ D k u + π * R := by
      rw [ha, D_smul, mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
      refine (D_add_vec _ _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 (sqrt_le_iff.2 ⟨hR, hw⟩) (sqrt_nonneg _) pi_pos.le
    have h2 := pow_le_pow_left₀ (zero_le_D _ _) hd 2
    unfold F
    rw [← exp_add, exp_le_exp]
    have h3 : D a (u * ρ⁻¹) ^ 2 ≤ 2 * (D k u ^ 2 + (π * R) ^ 2) := by
      nlinarith [sq_nonneg (D k u - π * R)]
    linarith [mul_le_mul_of_nonneg_left h3 hc.le]
  have hf' : Continuous fun u => exp (c * (π * R) ^ 2) * F (u * ρ⁻¹) := by fun_prop
  have hi : (∫ t in (0)..π * ρ⁻¹, F t) ≤ √(π / (c / 2 / 2)) * (1 + 2 * π * U) := by
    have h := band hm (half_pos hc) 0 (show 0 ≤ π * ρ⁻¹ by positivity)
    rw [zero_add] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (sqrt_nonneg _))
    rw [show π * ρ⁻¹ * (2 * b) = 2 * π * (b / ρ) by ring]
    gcongr
  calc
    _ ≤ √(dot k k) * (∫ u in (0)..π, exp (c * (π * R) ^ 2) * F (u * ρ⁻¹)) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on pi_pos.le
        ((exp_D_cont k c).intervalIntegrable _ _) (hf'.intervalIntegrable _ _) he) (sqrt_nonneg _)
    _ = √(dot k k) * ρ * (exp (c * (π * R) ^ 2) * (∫ t in (0)..π * ρ⁻¹, F t)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_right F
        (inv_ne_zero hρ.ne'), inv_inv, zero_mul, smul_eq_mul]
      ring
    _ ≤ _ := by
      have hi0 : 0 ≤ ∫ t in (0)..π * ρ⁻¹, F t :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => (exp_pos _).le
      gcongr

end Halfspace.Noise.Round
