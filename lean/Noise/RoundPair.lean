import Noise.RoundPairFlip
import Noise.RoundPairTie

/-! The signed pair cannot occur along a failing endpoint sequence. -/
namespace Halfspace.Noise.Round
open Real Filter Topology

/-- The first test pays for the full deficit up to a vanishing error.
Strictness on the joint ties supplies a second, uniformly positive projection. -/
theorem pair_case : PairCase := by
  intro q hq n s d p
  obtain ⟨φ,hφ,⟨c⟩⟩ := p.extract
  have hε : (0 : ℝ) < 1/1000 := by norm_num
  have hi := (d.comp φ hφ).two_test hq c.z_test c.y_test c.orth hε
  have hz := (c.z_limit q).abs
  rw [abs_zero] at hz
  obtain ⟨m,hm,hy,hz⟩ := (hi.and ((c.y_lower q).and (hz.eventually_le_const hε))).exists
  have he := mul_le_mul (c.target_bound m) hz (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at he
  have hs := sq_nonneg ((d.comp φ hφ).pr q c.z m - c.target m)
  linarith only [hm, pow_le_pow_left₀ (by norm_num) hy 2, (abs_le.mp he).1, hs,
    c.deficit_bound m, c.small m]

/-- info: 'Halfspace.Noise.Round.pair_case' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pair_case

end Halfspace.Noise.Round
