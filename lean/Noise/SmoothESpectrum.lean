import Noise.SmoothEDecay

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {n : ℕ → ℕ}

theorem end_p_pos (s : EndSeq n) (m : ℕ) : 1 / 2 ≤ s.p m := by
  unfold EndSeq.p; linarith [s.r_pos m]

theorem end_a_pos (s : EndSeq n) (m : ℕ) : 0 < √(s.p m) :=
  sqrt_pos.mpr (by linarith [end_p_pos s m])

theorem end_a_limit (s : EndSeq n) : Tendsto (fun m => √(s.p m)) atTop (𝓝 1) := by
  simpa [EndSeq.p] using ((tendsto_const_nhds (x := (1:ℝ))).sub (s.d_zero.pow 2)).sqrt

theorem end_b_limit (s : EndSeq n) : Tendsto s.b atTop (𝓝 0) := by
  simpa using! s.d_zero.mul s.ell_zero.sqrt

theorem scaled_b_limit (s : EndSeq n) (z : ℝ) :
    Tendsto (fun m => z / s.d m * s.b m) atTop (𝓝 0) := by
  have h (m : ℕ) : z / s.d m * s.b m = z * √(s.ell m) := by
    have := s.d_pos m
    rw [EndSeq.b]; field_simp
  simp only [h]
  simpa using s.ell_zero.sqrt.const_mul z

theorem peak_limit (s : EndSeq n) (z y : ℝ) :
    Tendsto (fun m => peak (s.b m) (√(s.p m)) (z / s.d m) y 0 cos) atTop (𝓝 (k0/2)) := by
  have e : (∫ x : ℝ, k x * gd 0 0 * cos 0) = k0 / 2 := by
    simp [integral_mul_const, k_mass, phi]
  rw [← e]
  unfold peak
  refine tendsto_integral_of_dominated_convergence (fun x => |k x| * gn 1)
    (fun m => Continuous.aestronglyMeasurable (by fun_prop)) (k_int.abs.mul_const _) ?_ ?_
  · intro m
    filter_upwards with x
    rw [norm_eq_abs, abs_mul, abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (mul_le_mul_of_nonneg_left (gd_bound 0 _) (abs_nonneg _))
  filter_upwards with x
  have h₁ : Tendsto (fun m => s.b m * (x-y) / (2*√(s.p m))) atTop (𝓝 0) := by
    simpa using! ((end_b_limit s).mul_const (x-y)).div ((end_a_limit s).const_mul 2) (by norm_num)
  have h₂ : Tendsto (fun m => z / s.d m * s.b m * ((x+y)/2)) atTop (𝓝 0) := by
    simpa using (scaled_b_limit s z).mul_const ((x+y)/2)
  exact (tendsto_const_nhds.mul ((gd_cont 0).continuousAt.tendsto.comp h₁)).mul (continuous_cos.continuousAt.tendsto.comp h₂)

theorem wave_limit (s : EndSeq n) {z : ℝ} (hz : 0 < z) (y : ℝ) :
    Tendsto (fun m => z / s.d m * √(s.p m) *
      wave (s.b m) (√(s.p m)) (z / s.d m) y 0 sin) atTop (𝓝 k0) := by
  have h : Tendsto (fun m => wave (s.b m) (√(s.p m)) (z / s.d m) y 1 cos) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => waveC 1 * s.d m / (z * √(s.p m))) atTop (𝓝 0) := by
      simpa using! (s.d_zero.const_mul (waveC 1)).div ((end_a_limit s).const_mul z) (by positivity)
    refine squeeze_zero_norm (fun m => ?_) hu
    rw [norm_eq_abs]
    have hd := s.d_pos m
    have ha := end_a_pos s m
    have hh := wave_cos_bound (s.b_pos m) ha (z / s.d m) y 1
    rw [abs_mul, abs_of_pos (show 0 < z / s.d m * √(s.p m) by positivity)] at hh
    rw [le_div_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_right hh hd.le using 1
    field_simp
  simp only [wave_sin (s.b_pos _) (end_a_pos s _)]
  simpa [show 2 * (k0 / 2) = k0 by ring] using ((peak_limit s z y).const_mul 2).add h

theorem avg_limit (s : EndSeq n) (z : ℝ) (hz : 0 < z) :
    Tendsto (fun m => (z / s.d m) ^ 2 * avgSpec (s.b m) (s.p m) 0 (z / s.d m))
      atTop (𝓝 (4 * k0)) := by
  let U (m : ℕ) (y : ℝ) := k y * (z / s.d m * √(s.p m) *
    wave (s.b m) (√(s.p m)) (z / s.d m) y 0 sin)
  have hi (m : ℕ) : Measurable (U m) := by
    have h : Continuous (fun r : ℝ × ℝ => g (r.1 + 2*(√(s.p m)*r.2) / s.b m) * gd 0 r.2 *
        sin (z / s.d m * (s.b m*r.1+√(s.p m)*r.2))) := by fun_prop
    exact k_cont.measurable.mul (measurable_const.mul h.stronglyMeasurable.integral_prod_right'.measurable)
  have ht : Tendsto (fun m => ∫ y, U m y) atTop (𝓝 (∫ y, k y * k0)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => |k y| * waveC 0)
      (fun m => (hi m).aestronglyMeasurable) (k_int.abs.mul_const _) ?_
      (Eventually.of_forall fun y => (wave_limit s hz y).const_mul (k y))
    intro m
    filter_upwards with y
    unfold U
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (wave_sin_bound (s.b_pos m) (end_a_pos s m) _ _ _) (abs_nonneg _)
  rw [integral_mul_const, k_mass, one_mul] at ht
  have h := (ht.const_mul 4).div (end_a_limit s) one_ne_zero
  rw [div_one] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [Pi.div_apply]
  rw [div_eq_iff (end_a_pos s m).ne', mul_comm _ (√(s.p m)), avg_wave (s.b_pos m)]

theorem averaged_spectrum (hs : SliceBounds) : AveragedSpectrum where
  band b w hb _ j _ := avg_band hs hb w j
  zero b w hb _ v := by simp only [avg_formula hs hb, gd_zero, phi_total]
  two b w hb _ v := by rw [avg_formula hs hb, gd2_mass, neg_zero, zero_add]
  decay := by
    let C (j : ℕ) := 8 * ((∫ y, |k y|) * waveC j)
    refine ⟨max 1 (max (C 0) (C 2)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    intro b w hb hw j hj t
    refine (avg_decay hb hw j t).trans ((le_trans ?_ (le_max_right _ _)))
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  limit := avg_limit
end
end Halfspace.Noise.Smoothing
