import Noise.CrossConc
import Noise.CrossProd
import Half.Moment

/-! The sine representation of the smoothed sign under the noise operator, and the
pointwise comparison of its integrand with the linear Gaussian term. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ}

/-- What is used of the cutoff. -/
theorem cut_bounds (q : EndCut) : ∃ P c : ℝ, 0 < P ∧ 0 < c ∧ (∀ u, |q.ψ u| ≤ P) ∧
    (∀ u, |q.ψ u| ≤ P * exp (-u ^ 2)) ∧ ∀ u, |q.ψ u - 1| ≤ c * u ^ 2 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1)
    q.continuous.continuousOn
  have h1 (u : ℝ) (h : 1 < |u|) : q.ψ u = 0 := q.support u (by linarith)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
  have hb (u : ℝ) : |q.ψ u| ≤ B := by
    by_cases h : |u| ≤ 1
    · exact hB u (abs_le.mp h)
    · rw [h1 u (not_le.mp h), abs_zero]; exact hB0
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp q.near
  refine ⟨(B + 1) * exp 1, (B + 1) / δ ^ 2, by positivity, by positivity, fun u => ?_, fun u => ?_,
    fun u => ?_⟩
  · have := one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith [hb u]
  · by_cases hu : |u| ≤ 1
    · rw [mul_assoc, ← exp_add]
      have : 1 ≤ exp (1 + -u ^ 2) := one_le_exp (by nlinarith [sq_abs u, abs_nonneg u])
      nlinarith [hb u]
    · rw [h1 u (not_le.mp hu), abs_zero]; positivity
  · by_cases hu : |u| < δ
    · rw [h (by simpa using hu), sub_self, abs_zero]; positivity
    · have k : 1 ≤ u ^ 2 / δ ^ 2 := by
        rw [one_le_div (by positivity), ← sq_abs u]; exact pow_le_pow_left₀ hδ.le (not_lt.mp hu) 2
      have k2 : |q.ψ u - 1| ≤ B + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_one]; linarith [hb u]
      calc _ ≤ (B + 1) * (u ^ 2 / δ ^ 2) := by nlinarith
        _ = _ := by ring

theorem sine_integrable (q : EndCut) {b : ℝ} (hb : 0 < b) (y : ℝ) :
    IntegrableOn (fun t => q.ψ (b * t) * sin (t * y) / t) (Set.Ioi 0) := by
  obtain ⟨P, -, hP, -, -, h, -⟩ := cut_bounds q
  have hg : Integrable (fun t : ℝ => P * |y| * exp (-b ^ 2 * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  refine hg.integrableOn.mono' ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => ?_))
  · refine ContinuousOn.aestronglyMeasurable (fun t ht => ContinuousAt.continuousWithinAt ?_)
      measurableSet_Ioi
    have hψ := q.continuous
    have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    fun_prop (disch := assumption)
  · have ht' : 0 < t := ht
    rw [norm_eq_abs, abs_div, abs_mul, abs_of_pos ht', div_le_iff₀ ht']
    have k1 := h (b * t)
    have k2 : |sin (t * y)| ≤ t * |y| := by
      refine abs_sin_le_abs.trans_eq ?_; rw [abs_mul, abs_of_pos ht']
    calc _ ≤ P * exp (-(b * t) ^ 2) * (t * |y|) := by gcongr
      _ = _ := by rw [show -(b * t) ^ 2 = -b ^ 2 * t ^ 2 by ring]; ring

/-- Weighted mean of the smoothed sign after noise, as one integral in the frequency. -/
theorem noise_sine (q : EndCut) (a : Fin n → ℝ) {b e : ℝ} (hb : 0 < b) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8)
    (D : Cube n → ℝ) :
    IntegrableOn (fun t => Ex fun x => D x * (q.ψ (b * t) * (modP a e t * sin (lin (angV a e t) x)) / t))
      (Set.Ioi 0) ∧
    Ex (fun x => D x * T (1 - 2 * e) (fun y => q.g (lin a y / b)) x) =
      2 / π * ∫ t in Set.Ioi (0 : ℝ),
        Ex fun x => D x * (q.ψ (b * t) * (modP a e t * sin (lin (angV a e t) x)) / t) := by
  have rep (t : ℝ) : (Ex fun x => D x * (q.ψ (b * t) * (modP a e t * sin (lin (angV a e t) x)) / t)) =
      ∑ x : Cube n, ∑ y : Cube n, D x * kernel (1 - 2 * e) x y / 2 ^ n / 2 ^ n *
        (q.ψ (b * t) * sin (t * lin a y) / t) := by
    rw [Ex, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [← T_sin a h0 h1, T, Ex, sum_div, mul_sum, sum_div, mul_sum, sum_div]
    exact sum_congr rfl fun y _ => by ring
  have hi (x y : Cube n) : IntegrableOn (fun t => D x * kernel (1 - 2 * e) x y / 2 ^ n / 2 ^ n *
      (q.ψ (b * t) * sin (t * lin a y) / t)) (Set.Ioi 0) := (sine_integrable q hb _).const_mul _
  simp only [rep]
  refine ⟨integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, ?_⟩
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, Ex, sum_div, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y, T, Ex, sum_div, mul_sum, sum_div, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul, q.sine b hb]
  ring

/-- One integrand against its linear Gaussian value. R is the modulus, Q the Gaussian,
θ the phase, w its error, S the form. -/
theorem integrand_error {ψ P c b t R Q A S w r : ℝ} (ht : 0 < t) (hψ : |ψ| ≤ P)
    (hc : |ψ - 1| ≤ c * (b * t) ^ 2) (hR : ψ ≠ 0 → |R - Q| ≤ A) (hQ : 0 ≤ Q)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hA : 0 ≤ A) :
    |ψ * (R * sin (r * (t * S) + w)) / t - r * S * Q| ≤
      P * A / t + P * Q * |w| / t + P * Q * |S| ^ 3 * t ^ 2 + c * (b * t) ^ 2 * |S| * Q := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hψ
  have e : ψ * (R * sin (r * (t * S) + w)) / t - r * S * Q =
      ψ * (R - Q) * sin (r * (t * S) + w) / t +
      ψ * Q * (sin (r * (t * S) + w) - sin (r * (t * S))) / t +
      ψ * Q * (sin (r * (t * S)) - r * (t * S)) / t + (ψ - 1) * (r * S) * Q := by
    field_simp; ring
  have b1 : |ψ * (R - Q) * sin (r * (t * S) + w) / t| ≤ P * A / t := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos ht]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have h1 := abs_sin_le_one (r * (t * S) + w)
    by_cases h : ψ = 0
    · rw [h]; simp; positivity
    · calc _ ≤ P * A * 1 := mul_le_mul (mul_le_mul hψ (hR h) (abs_nonneg _) hP) h1
              (abs_nonneg _) (mul_nonneg hP hA)
        _ = _ := mul_one _
  have b2 : |ψ * Q * (sin (r * (t * S) + w) - sin (r * (t * S))) / t| ≤ P * Q * |w| / t := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hQ]
    have := abs_sin_sub_sin_le (r * (t * S) + w) (r * (t * S))
    rw [add_sub_cancel_left] at this
    refine div_le_div_of_nonneg_right ?_ ht.le
    exact mul_le_mul (mul_le_mul_of_nonneg_right hψ hQ) this (abs_nonneg _) (mul_nonneg hP hQ)
  have b3 : |ψ * Q * (sin (r * (t * S)) - r * (t * S)) / t| ≤ P * Q * |S| ^ 3 * t ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hQ, div_le_iff₀ ht]
    have k := abs_sin_sub_le (r * (t * S))
    have k2 : |r * (t * S)| ≤ t * |S| := by
      rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hr]
      exact mul_le_of_le_one_left (by positivity) hr1
    have k3 := pow_le_pow_left₀ (abs_nonneg _) k2 3
    have k4 : |sin (r * (t * S)) - r * (t * S)| ≤ |S| ^ 3 * t ^ 3 := by
      have : 0 ≤ (t * |S|) ^ 3 := by positivity
      nlinarith
    calc _ ≤ P * Q * (|S| ^ 3 * t ^ 3) := by gcongr
      _ = _ := by ring
  have b4 : |(ψ - 1) * (r * S) * Q| ≤ c * (b * t) ^ 2 * |S| * Q := by
    rw [abs_mul, abs_mul, abs_of_nonneg hQ, abs_mul, abs_of_nonneg hr]
    have : r * |S| ≤ |S| := mul_le_of_le_one_left (abs_nonneg _) hr1
    have := (abs_nonneg _).trans hc
    gcongr
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) b4)

end
end Halfspace.Noise.Cross
