import Noise.SmoothSine

/-! Residual estimates and the cutoff used in the endpoint argument. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
noncomputable section

theorem tail_aux (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |1 - g x| * |x| ^ j ≤ 2 * ∫ t in Set.Ioi x, |t| ^ j * |k t| := by
  rw [g_tail_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs (by positivity)).trans ?_
  rw [← integral_mul_const]
  refine setIntegral_mono_on (k_int.abs.mul_const _).integrableOn
    (k_abs_int j).integrableOn measurableSet_Ioi (fun t (ht : x < t) => ?_)
  rw [mul_comm, abs_of_nonneg hx, abs_of_nonneg (hx.trans ht.le)]
  gcongr

theorem tail_pow (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x, |Real.sign x - g x| * |x| ^ j ≤ C := by
  let A := ∫ t : ℝ, |t| ^ j * |k t|
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  have h (x : ℝ) (hx : 0 < x) : |Real.sign x - g x| * |x| ^ j ≤ 2 * A + 1 := by
    rw [Real.sign_of_pos hx]
    refine (tail_aux j hx.le).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (k_abs_int j) (Eventually.of_forall fun _ => by positivity))
      (by norm_num)
  refine ⟨2 * A + 1, by positivity, fun x => ?_⟩
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · exact h x hx
  · rw [Real.sign_zero, g_zero, sub_self, abs_zero, zero_mul]
    positivity
  · simpa only [Real.sign_neg, odd, neg_sub_neg, abs_sub_comm (g x), abs_neg]
      using h (-x) (neg_pos.mpr hx)

theorem tail (j : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x, |Real.sign x - g x| * (1 + |x| ^ j) ≤ C := by
  obtain ⟨A, ha, a⟩ := tail_pow 0
  obtain ⟨B, hb, b⟩ := tail_pow j
  refine ⟨A + B, by positivity, fun x => ?_⟩
  rw [mul_add]
  simpa only [pow_zero] using add_le_add (a x) (b x)

theorem g_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (g_deriv x).continuousAt

theorem first_int : IntegrableOn (fun x => 2 * x * (1 - g x)) (Set.Ioi 0) := by
  obtain ⟨A, _, a⟩ := tail_pow 1
  obtain ⟨B, _, b⟩ := tail_pow 3
  refine ((integrable_inv_one_add_sq.const_mul (2 * (A + B))).integrableOn).mono'
    (Continuous.aestronglyMeasurable (by have := g_cont; fun_prop)) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x (hx : 0 < x)
  have h := add_le_add (a x) (b x)
  rw [Real.sign_of_pos hx, abs_of_pos hx, pow_one] at h
  rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

theorem boundary : Tendsto (fun x : ℝ => x ^ 2 * (1 - g x)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => ∫ t in Set.Ioi x, |t| ^ 2 * |k t|) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  refine squeeze_zero_norm' ?_ (show Tendsto (fun x => 2 * ∫ t in Set.Ioi x, |t| ^ 2 * |k t|)
      atTop (𝓝 0) by simpa using h.const_mul 2)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact tail_aux 2 hx

theorem half_moment : (∫ x in Set.Ioi (0 : ℝ), x * (1 - g x)) = 0 := by
  have hu (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have hv (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - g t) (-(2 * k x)) x :=
    (g_deriv x).const_sub 1
  have hi : IntegrableOn (fun x : ℝ => x ^ 2 * -(2 * k x)) (Set.Ioi 0) := by
    convert ((k_pow_int 2).const_mul (-2)).integrableOn using 1
    funext x
    ring
  have z : Tendsto (fun x : ℝ => x ^ 2 * (1 - g x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun x : ℝ => x ^ 2 * (1 - g x)) := by have := g_cont; fun_prop
    simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have e := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (u := fun x : ℝ => x ^ 2) (v := fun x => 1 - g x)
    (u' := fun x => 2 * x) (v' := fun x => -(2 * k x))
    (fun x _ => hu x) (fun x _ => hv x) hi first_int z boundary
  have h : (∫ x in Set.Ioi (0 : ℝ), x ^ 2 * k x) = 0 := by
    have a := even_integral (f := fun x => x ^ 2 * k x) (fun x => by rw [neg_sq, k_even])
    have b : (∫ x : ℝ, x ^ 2 * k x) = 0 := k_moment 1
    linarith
  simp only [show ∀ x : ℝ, x ^ 2 * -(2 * k x) = -2 * (x ^ 2 * k x) by intro; ring,
    mul_assoc (2 : ℝ), integral_const_mul, h] at e
  linarith

theorem moment : (∫ x : ℝ, x * (Real.sign x - g x)) = 0 := by
  rw [even_integral (f := fun x => x * (Real.sign x - g x))
    (fun x => by rw [Real.sign_neg, odd]; ring)]
  have e : (∫ x in Set.Ioi (0 : ℝ), x * (Real.sign x - g x)) = 0 := by
    refine Eq.trans ?_ half_moment
    exact setIntegral_congr_fun measurableSet_Ioi
      fun x hx => by rw [Real.sign_of_pos (show 0 < x from hx)]
  rw [e, mul_zero]

def cut : EndCut where
  g := g
  ψ := ψ
  k := k
  odd := odd
  lip := lip
  deriv := g_deriv
  tail := tail
  moment := moment
  continuous := ψ_cont
  near := ψ_near
  support := ψ_support
  sine := sine
  k_cont := k_cont
  k_tail := k_tail
  k_mass := k_mass
  k_first := by simpa only [zero_add, pow_one] using k_moment 0
  spectrum := spectrum
  spectrum_first := spectrum_first

theorem cut_exists : Nonempty EndCut := ⟨cut⟩

end
end Halfspace.Noise.Smoothing
