import Noise.SmoothEEnvelope

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {n : ℕ → ℕ}

theorem coeffE_bound (hs : AveragedSpectrum) (s : EndSeq n) :
    ∃ C : ℝ, 0 < C ∧ ∀ m z, |coeffE s m z| ≤ C := by
  obtain ⟨C, hp, hc⟩ := hs.decay
  exact ⟨C, hp, fun m z => hc _ _ (s.b_pos m) (end_p_pos s m) 0 (Or.inl rfl) _⟩

theorem remE_bound (hs : AveragedSpectrum) (s : EndSeq n) {C : ℝ} (hp : 0 < C)
    (hc : ∀ m z, |coeffE s m z| ≤ C) :
    ∀ᶠ m in atTop, ∀ z : ℝ, 0 < z →
    |remE s m z| ≤ C * rateE s m * boundE z + |coeffE s m z - 4*k0| * boundJ z := by
  filter_upwards [s.mass_eventually, (s.d_zero.pow 2).eventually_le_const
    (show (0:ℝ)^2 < 1/4 by norm_num)] with m hm hd z hz
  have hl := s.ell_pos m
  have hβ : 0 ≤ s.β m := sum_nonneg fun _ _ => by positivity
  have hr : 0 ≤ rateE s m := by unfold rateE; positivity
  have he := boundE_pos z
  have hh : |coeffE s m z * (diffE s m z - jE s m z)| ≤
      C * (s.ell m * rateE s m * boundE z) := by
    by_cases h : 1 / 50 < s.b m * |z / s.d m|
    · have hb := hs.band (s.b m) (s.p m) (s.b_pos m) (by linarith [end_p_pos s m]) 0 (Or.inl rfl)
      rw [coeffE, hb.support _ h, mul_zero, zero_mul, abs_zero]; positivity
    rw [abs_mul]
    exact mul_le_mul (hc _ _) (diffE_bound s m hm hd hz (le_of_not_gt h)) (abs_nonneg _) hp.le
  have hj := mul_le_mul_of_nonneg_left (jE_bound s m hz) (abs_nonneg (coeffE s m z - 4*k0))
  rw [remE, abs_div, abs_of_pos hl, div_le_iff₀ hl,
    show coeffE s m z * diffE s m z - 4*k0*jE s m z =
      coeffE s m z * (diffE s m z - jE s m z) + (coeffE s m z - 4*k0)*jE s m z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (coeffE s m z - 4*k0)]
  linarith only [hh,hj]

theorem remE_zero (hs : AveragedSpectrum) (s : EndSeq n) :
    Tendsto (fun m => ∫ z in Set.Ioi (0 : ℝ), remE s m z) atTop (𝓝 0) := by
  obtain ⟨C,hp,hc⟩ := coeffE_bound hs s
  have hb := remE_bound hs s hp hc
  have hm (m : ℕ) : Continuous (avgSpec (s.b m) (s.p m) 0) :=
    (hs.band _ _ (s.b_pos m) (by linarith [end_p_pos s m]) 0 (Or.inl rfl)).cont
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Set.Ioi (0:ℝ))) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (l := atTop) (μ := volume.restrict (Set.Ioi 0)) (F := remE s) (f := fun _ => 0) (fun z => C * boundE z + (C + |4*k0|) * boundJ z)
    (Eventually.of_forall fun m => ?_) ?_
    ((boundE_int.const_mul _).add (boundJ_int.const_mul _)) ?_
  · unfold remE coeffE diffE sparseCF jE endJ R4
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [hb, (rateE_zero s).eventually_le_const zero_lt_one] with m h hr
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
    rw [norm_eq_abs]
    exact (h z hz).trans (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp.le hr) (boundE_pos z))
      (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (add_le_add (hc _ _) le_rfl)) (boundJ_pos z)))
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with z hz
    have h1 := ((rateE_zero s).const_mul C).mul_const (boundE z)
    have h2 := ((hs.limit s z hz).sub_const (4*k0)).abs.mul_const (boundJ z)
    refine squeeze_zero_norm' (a := fun m => C * rateE s m * boundE z +
        |coeffE s m z - 4*k0| * boundJ z) (hb.mono fun m h => by rw [norm_eq_abs]; exact h z hz) ?_
    simpa [coeffE] using! h1.add h2
end
end Halfspace.Noise.Smoothing
