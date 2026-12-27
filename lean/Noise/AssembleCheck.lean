import Noise.AssembleCompact
import Noise.AssembleControls

/-! Check the finished proof against the independent Mathlib-only statement
without unfolding any lemma from the proof. The controls have explicit refutations. -/

theorem NoiseChallenge.verified : NoiseChallenge.compact :=
  Halfspace.Noise.regular_noise_compact
