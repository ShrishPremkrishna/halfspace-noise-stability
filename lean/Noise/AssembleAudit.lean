import Noise.AssembleCheck

/-! Run with build.py Noise/AssembleAudit. The Lean output is in
.out/Noise/AssembleAudit.log and is recorded in audit-compact.txt. -/

#print Halfspace.Cube
#print Halfspace.sg
#print Halfspace.lin
#print Halfspace.Ex
#print Halfspace.Noise.walsh
#print Halfspace.Noise.coeff
#print Halfspace.Noise.stab
#print Halfspace.Noise.threshold
#print Halfspace.Noise.Wins
#print Halfspace.Noise.CompactGoal
#print NoiseChallenge.statement
#print NoiseChallenge.compact
#print NoiseChallenge.allowOne
#print NoiseChallenge.threeOverPi

#check Halfspace.Noise.regular_noise_compact
#check NoiseChallenge.verified
#check Halfspace.Noise.reject_allow_one
#check Halfspace.Noise.reject_three_over_pi

#print axioms Halfspace.Noise.regular_noise_compact
#print axioms NoiseChallenge.verified
#print axioms Halfspace.Noise.challenge_exact
#print axioms Halfspace.Noise.reject_allow_one
#print axioms Halfspace.Noise.reject_three_over_pi
