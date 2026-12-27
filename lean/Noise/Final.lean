import Noise.RoundRegular
import Noise.RoundPair
import Noise.EndEstimates
import Noise.SmoothMain
import Noise.CrossFinal
import Noise.CrossProj
import Noise.NearMain
import Noise.AssembleCompact

/-! Strict comparison with the arcsine curve on the Boolean cube. -/
namespace Halfspace.Noise

theorem end_rounding : EndRounding :=
  Round.end_rounding_of_cases Round.many_halves Round.pair_case Round.regular_cases

/-- There is a universal interval [r₀,1) on which every halfspace,
with either tie value, strictly beats the Gaussian comparison. -/
theorem noise_near_one : NearOneGoal :=
  near_of_endpoint end_estimates end_smooth end_cross end_projections end_rounding

/-- One absolute coordinate bound suffices simultaneously at all 0 < r < 1. -/
theorem regular_noise : FullGoal :=
  full_of_near noise_near_one regular_noise_compact

end Halfspace.Noise
