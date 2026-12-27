import Noise.SmoothCovariance
import Noise.SmoothSaving
import Noise.SmoothEFlipped

/-! The normalized expansion and the two independent lower bounds of §5. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Topology
noncomputable section
variable {n : ℕ → ℕ}

theorem expansion (hg : GaussianComparison) (s : EndSeq n) :
    s.Approx (s.gain cut) s.mainTerm := by
  have hs := averaged_spectrum slice_bounds
  have h₁ := unflipped_comparison s
  have h₂ := covariance_comparison hs s
  have h₃ := flipped_comparison hs s
  have h₄ := hg s
  unfold EndSeq.Approx at *
  have h := ((h₁.add h₂).add h₃).add h₄
  simp only [add_zero] at h
  refine h.congr fun m => ?_
  simp only [EndSeq.gain]
  ring

theorem lower_of_expansion (s : EndSeq n) (h : s.Approx (s.gain cut) s.mainTerm)
    {f e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ m, f m - e m * s.scale m ≤ s.mainTerm m) :
    s.Lower (s.gain cut) f := by
  intro ε hε
  unfold EndSeq.Approx at h
  filter_upwards [h.eventually (le_mem_nhds (show -(ε / 2) < 0 by linarith)),
    he.eventually (ge_mem_nhds (show 0 < ε / 2 by linarith))] with m hm he'
  have a : -(ε / 2) * s.scale m ≤ s.gain cut m - s.mainTerm m :=
    (le_div_iff₀ (s.scale_pos m)).mp hm
  have b := mul_le_mul_of_nonneg_right he' (s.scale_pos m).le
  linarith only [a, b, hf m]

theorem smooth_bounds (hg : GaussianComparison) : SmoothBounds cut where
  expansion := expansion hg
  saving := by
    refine ⟨2 * k0 * endSaving, mul_pos (mul_pos (by norm_num) k0_pos) endSaving_pos,
      fun s => lower_of_expansion s (expansion hg s) (e := fun _ => 0)
        tendsto_const_nhds (fun m => ?_)⟩
    simpa only [zero_mul, sub_zero] using main_saving s m
  light := by
    intro n s
    have h : Tendsto (fun m => lossFactor * √(s.ell m)) atTop (𝓝 0) := by
      simpa using s.ell_zero.sqrt.const_mul lossFactor
    exact lower_of_expansion s (expansion hg s) h (main_light s)

end
end Halfspace.Noise.Smoothing
