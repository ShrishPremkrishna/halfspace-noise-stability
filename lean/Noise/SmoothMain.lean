import Noise.SmoothBounds
import Noise.SmoothEGaussian

/-! The smooth part of the endpoint decomposition, including both savings. -/

namespace Halfspace.Noise

theorem smooth_cut_bounds : SmoothBounds Smoothing.cut :=
  Smoothing.smooth_bounds Smoothing.gaussian_comparison

/-- The proof uses the established mask and loss estimates directly. -/
theorem end_smooth : EndSmooth := fun _ => ⟨Smoothing.cut, smooth_cut_bounds⟩

end Halfspace.Noise
