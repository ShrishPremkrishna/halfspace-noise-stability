import Noise.AssembleHomogeneous
import Noise.AssembleAffine
import Noise.KernelThreshold

/-! Strict comparison at every correlation in a compact range away from one. -/
namespace Halfspace.Noise
open Real

/-- A single regularity cutoff works in every finite dimension for every
threshold, either uniform tie convention and all correlations in (0,R]. -/
theorem regular_noise_compact : CompactGoal := by
  intro R hR hR'
  obtain ⟨η,hη,small⟩ := homogeneous_compact hR hR'
  obtain ⟨δ,hδ,large⟩ := large_threshold_compact hR hR' hη
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro r hr hr' n a s b hb ha hd
  obtain ⟨s',-,hne,hf⟩ := threshold_shift a s b hb hη
  rw [hf]
  rcases le_total |s'| η with h | h
  · obtain ⟨u,hu,hmax,hstrict,hl⟩ :=
      strict_lift a s' ha (fun i => (hd i).trans (min_le_right _ _)) h hne
    exact (small r hr hr' _ u hu hmax hstrict).trans_le (hl r hr.le (hr'.trans hR'.le))
  · exact large r hr.le hr' _ a ha (fun i => (hd i).trans (min_le_left _ _)) s' h

end Halfspace.Noise
