import Noise.RoundExtract
import Noise.RoundStable

/-! The regular cases reduce to two exceptional configurations. -/
namespace Halfspace.Noise.Round
open Real Filter Finset Topology

theorem regular_cases : RegularCases := by
  intro q h n s d
  change Extracted d
  by_cases hf : ∃ᶠ m in atTop, d.L.p = 0 ∧ dot (d.w m) (d.w m) ≤ 1/2
  · obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop hf
    let e := d.comp φ hφ
    have hb (m) : Short.σ e m ∈ Set.Icc (0 : ℝ) e.R :=
      ⟨sqrt_nonneg _, (sqrt_le_sqrt (e.norm m)).trans_eq (sqrt_sq e.rpos)⟩
    obtain ⟨t,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hb
    apply Extracted.of_comp (φ := φ) (hφ := hφ)
    apply Extracted.of_comp (φ := ψ) (hφ := hψ)
    refine (e.comp ψ hψ).extract fun η hη => ?_
    exact (Short.stable (e.comp ψ hψ) h (hf 0).1 (t := t) ht
      (fun m => (hf (ψ m)).2) η hη).mono fun _ hm => Or.inl hm
  · refine d.extract fun η hη => ?_
    obtain ⟨c,hc,hcases⟩ := long_cases η hη
    filter_upwards [not_frequently.mp hf, d.no_test h (half_pos hc)] with m hm hd
    exact hcases _ _ _ (d.half m) (fun hp => lt_of_not_ge fun hn => hm ⟨hp,hn⟩)
      (hd.trans_lt (half_lt_self hc))

/-- info: 'Halfspace.Noise.Round.regular_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms regular_cases

end Halfspace.Noise.Round
