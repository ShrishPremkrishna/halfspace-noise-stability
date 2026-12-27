import Noise.SmoothESpectrum

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {d r b : ℝ} {n : ℕ → ℕ}

def gs (b x : ℝ) := g (x / b)
def smCond (r b x : ℝ) := ∫ y, gs b y * gKernel r x y

@[fun_prop] theorem gs_cont (b : ℝ) : Continuous (gs b) := by unfold gs; fun_prop
theorem gs_bound (b x : ℝ) : |gs b x| ≤ M := g_bound _

theorem end_r_range (s : EndSeq n) (m : ℕ) : 0 < s.r m ∧ s.r m < 1 ∧ s.r m ^ 2 < 1 := by
  have hp : 0 < s.r m := s.r_pos m
  have h : s.r m < 1 := by unfold EndSeq.r; nlinarith [s.d_pos m]
  exact ⟨hp,h,by nlinarith⟩

theorem end_sigma (s : EndSeq n) (m : ℕ) :
    √(1 - s.r m ^ 2) = 2 * s.d m * √(s.p m) := by
  have hd := s.d_pos m
  have hp := end_p_pos s m
  refine (sqrt_eq_iff_eq_sq (sub_nonneg.mpr (end_r_range s m).2.2.le) (by positivity)).mpr ?_
  rw [mul_pow, sq_sqrt (by linarith)]
  unfold EndSeq.p EndSeq.r; ring

theorem rotate_mean (s : EndSeq n) (m : ℕ) :
    normalF s m = Eg (fun x => gs (s.b m) x * smCond (s.r m) (s.b m) x) := by
  let d := s.d m
  let b := s.b m
  let r := s.r m
  let a := √(1 - d ^ 2)
  have hd : d ^ 2 < 1 := by unfold d; linarith [s.r_pos m]
  have hr : r ^ 2 < 1 := (end_r_range s m).2.2
  have e : √(1 - r ^ 2) = 2 * d * a := end_sigma s m
  let U (x y : ℝ) := (gs b y * gs b (y - 2*d*x)) * (gKernel d x y * phi x)
  have hi : Integrable (Function.uncurry U) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry U) := by unfold U Function.uncurry gKernel; fun_prop
    refine ((gKernel_joint_int hd).const_mul (M ^ 2)).mono' hc.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Function.uncurry,U]
    rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (gKernel_pos hd _ _) (phi_pos _)), abs_mul, sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (gs_bound _ _) (gs_bound _ _) (abs_nonneg _) M_pos.le)
      (mul_pos (gKernel_pos hd _ _) (phi_pos _)).le
  have hl (x : ℝ) : (∫ y, U x y) = F b (s.p m) 0 (d*x) * phi x := by
    have he (y : ℝ) : U x y = (gs b y * gs b (y-2*d*x) * gKernel d x y) * phi x := by
      unfold U; ring
    simp only [he, integral_mul_const]
    rw [gKernel_integral hd x (fun y => gs b y * gs b (y-2*d*x))]
    simp only [Eg, F, pair, gs, gd_zero, EndSeq.p, show ∀ y, √(1-d^2)*y+d*x-2*d*x =
      √(1-d^2)*y-d*x by intro; ring]
    rfl
  have ht (y : ℝ) : (∫ x, U x y) = gs b y * smCond r b y * phi y := by
    have he (x : ℝ) : U x y = gs b y * (gs b (y-2*d*x) * gKernel d y x) * phi y := by
      unfold U
      rw [gKernel_symm hd]; ring
    simp only [he, integral_mul_const, integral_const_mul]
    rw [gKernel_integral hd y (fun x => gs b (y-2*d*x)), smCond, gKernel_integral hr]
    have hx : Eg (fun z => gs b (y-2*d*(a*z+d*y))) =
        Eg (fun z => gs b (√(1-r^2)*z+r*y)) := by
      rw [Eg, Eg, ← integral_neg_eq_self (fun z => gs b (y-2*d*(a*z+d*y))*phi z)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [phi_neg, e, show y-2*d*(a*(-z)+d*y) = 2*d*a*z+r*y by
        change _ = 2*d*a*z+(1-2*d^2)*y
        ring]
    exact congrArg (fun t => gs b y * t * phi y) hx
  simpa only [hl, ht, normalF, Eg] using! integral_integral_swap hi

theorem smooth_cross (hr : r ^ 2 < 1) (b : ℝ) :
    Eg (fun x => Real.sign x * smCond r b x) = Eg (fun x => gs b x * H r 0 x) := by
  let U (x y : ℝ) := (Real.sign x * gs b y) * (gKernel r x y * phi x)
  have hi : Integrable (Function.uncurry U) (volume.prod volume) := by
    have hc : Measurable (Function.uncurry U) := by unfold U Function.uncurry gKernel; fun_prop
    refine ((gKernel_joint_int hr).const_mul M).mono' hc.aestronglyMeasurable ?_
    filter_upwards with z
    dsimp only [Function.uncurry,U]
    rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (gKernel_pos hr _ _) (phi_pos _)), abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)).trans (gs_bound _ _))
      (mul_pos (gKernel_pos hr _ _) (phi_pos _)).le
  have hl (x : ℝ) : (∫ y, U x y) = Real.sign x * smCond r b x * phi x := by
    have h (y : ℝ) : U x y = Real.sign x * (gs b y * gKernel r x y) * phi x := by unfold U; ring
    simp only [h, integral_mul_const, integral_const_mul, smCond]
  have ht (y : ℝ) : (∫ x, U x y) = gs b y * H r 0 y * phi y := by
    have h (x : ℝ) : U x y = gs b y * (Real.sign (x-0) * gKernel r y x) * phi y := by
      unfold U; rw [gKernel_symm hr]; ring_nf
    simp only [h, integral_mul_const, integral_const_mul, gKernel_sign hr]
  simpa only [hl, ht, Eg] using integral_integral_swap hi
end
end Halfspace.Noise.Smoothing
