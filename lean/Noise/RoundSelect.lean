import Noise.RoundNonres
import Noise.RoundPeak

/-! Every endpoint failure has a subsequence with a single local lattice. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory Finset
noncomputable section
variable {n : ℕ → ℕ} {s : EndSeq n} (q : EndCut)

theorem Nonresonant.vanish (h : Nonresonant s) :
    Tendsto (fun m => ∫ t in Set.Ioi (0 : ℝ), part q (s.a m) (s.b m) t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC,hc⟩ := spec_decay q
  have hlim : Tendsto (fun M : ℝ => C * √(π / (1/2/2)) * (1 / M ^ 2 + 4 / M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => 1 / M^2) atTop (𝓝 0) :=
      (tendsto_pow_atTop two_ne_zero).const_div_atTop _
    have h2 : Tendsto (fun M : ℝ => 4 / M) atTop (𝓝 0) := tendsto_id.const_div_atTop _
    simpa using (h1.add h2).const_mul (C * √(π / (1/2/2)))
  obtain ⟨M,hM,hM'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (gt_mem_nhds (half_pos hε)))).exists
  let K := √(π / (1/4/2)) * (1 + 2*M)
  have hK : 0 < K := by unfold K; positivity
  let δ := ε / 2 / K
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h.part_small q M hδ, small_bits s] with m hm hs
  have hb := s.b_pos m
  let T := M / s.b m
  have hT : 0 < T := by unfold T; positivity
  let g := part q (s.a m) (s.b m)
  have hi : Integrable g := part_int q _ hb
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.integrableOn (s := Set.Ioc 0 T)) hi.integrableOn
  rw [Set.Ioc_union_Ioi_eq_Ioi hT.le] at hsplit
  have htail : |∫ t in Set.Ioi T, g t| < ε / 2 :=
    (part_tail q hb hs hC hc hM).trans_lt hM'
  have hnear : |∫ t in Set.Ioc 0 T, g t| ≤ ε / 2 := by
    have hc' : IntegrableOn (fun t => δ * exp (-(1/4) * D (s.a m) t ^ 2)) (Set.Ioc 0 T) := ((exp_D_cont (s.a m) (1/4)).const_mul δ).integrableOn_Ioc (a := 0) (b := T)
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hi.abs.integrableOn hc'
      measurableSet_Ioc hm).trans ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hT.le]
    have e := band hs (show (0 : ℝ) < 1 / 4 by norm_num) 0 hT.le
    rw [zero_add, show T * (2 * s.b m) = 2*M by unfold T; field_simp] at e
    exact (mul_le_mul_of_nonneg_left e hδ.le).trans_eq (div_mul_cancel₀ _ hK.ne')
  rw [Real.dist_eq, sub_zero, hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem Nonresonant.residual_zero (h : Nonresonant s) :
    Tendsto (fun m => Ex (fun x => s.res q m x * s.S m x) / s.b m ^ 2) atTop (𝓝 0) := by
  have he := (h.vanish q).const_mul (1 / π)
  rw [mul_zero] at he
  exact he.congr fun m => (part_eq q s m).symm

/-- The estimates available on every further subsequence. -/
structure Inputs (q : EndCut) : Prop where
  smooth : SmoothBounds q
  cross : ∀ {n} (s : EndSeq n),
    s.Approx (s.cross q) (fun m => k0 / s.d m * Ex (fun x => s.res q m x * s.S m x))
  proj : Projections q

lemma failure (s : EndSeq n) (m : ℕ) : s.gain q m + s.cross q m + s.energy q m ≤ 0 := by
  rw [← s.decomp, sub_nonpos]
  exact s.fail m

lemma energy_pos (s : EndSeq n) (m : ℕ) : 0 ≤ s.energy q m := by
  have hr : 0 < s.r m := s.r_pos m
  unfold EndSeq.energy stab
  exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hr.le _) (sq_nonneg _)

variable {q}

theorem Inputs.resonant (h : Inputs q) (s : EndSeq n) : ¬ Nonresonant s := by
  intro hn
  obtain ⟨c,hc,hg⟩ := h.smooth.saving
  have he : Tendsto (fun m => s.cross q m / s.scale m) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun m => (s.cross q m - k0 / s.d m * Ex
        (fun x => s.res q m x * s.S m x)) / s.scale m) atTop (𝓝 0) := h.cross s
    have h₂ := h₁.add ((hn.residual_zero q).const_mul k0)
    rw [mul_zero, add_zero] at h₂
    refine h₂.congr fun m => ?_
    rw [s.b_sq, EndSeq.scale]
    have := s.d_pos m
    have := s.ell_pos m
    field_simp
    ring
  obtain ⟨m,hm,hg'⟩ := ((he.eventually (lt_mem_nhds (show -(c / 2) < 0 by linarith))).and
    (hg s (c/2) (half_pos hc))).exists
  rw [lt_div_iff₀ (s.scale_pos m)] at hm
  linarith [energy_pos q s m, failure q s m]

theorem Inputs.select (h : Inputs q) (s : EndSeq n) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (Data (s.comp φ hφ)) := by
  obtain ⟨φ,hφ,⟨P⟩⟩ := peak_of_resonant s (h.resonant s)
  obtain ⟨ψ,hψ,d⟩ := P.extract
  exact ⟨φ ∘ ψ, hφ.comp hψ, d⟩

end
end Halfspace.Noise.Round
