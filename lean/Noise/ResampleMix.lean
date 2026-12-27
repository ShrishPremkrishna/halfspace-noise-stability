import Noise.ResampleHeat
import Noise.ResampleSum
import Noise.GaussDerivatives

/-! Conditional interpolation. Here t is the square root of the correlation,
a is the threshold, and s runs from zero (Gaussian) to one (noisy cube). -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {t s C R : ℝ}

def HeatBound (t C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ∀ b s z : ℝ, |s| ≤ 1 → |heat j t b s z| ≤ C * t^j

theorem heat_bounds (hR : 0 < R) (hR' : R < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t^2 ≤ R → HeatBound t C := by
  obtain ⟨C, hc, h⟩ := gauss_derivatives R hR hR'
  refine ⟨C, hc, fun t ht ht' j hj hj' b s z hs => ?_⟩
  obtain ⟨hpos, hd⟩ := heatDen_lower (ht'.trans_lt hR') hs
  let y := (b+t*z) / heatDen t s
  have htR := (Real.le_sqrt (by positivity) hR.le).mpr ht'
  have hu := ((h t ht htR (-(y * √(1-t^2))) 0).2 j hj hj').2
  simp only [H_spatial, mul_zero, zero_sub, neg_neg, mul_div_cancel_right₀ _ hpos.ne', abs_mul,
      abs_pow, abs_of_nonneg (div_nonneg ht hpos.le)] at hu
  rw [heat, abs_mul, abs_pow, abs_of_nonneg (div_nonneg ht (hpos.trans_le hd).le)]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg ht (hpos.trans_le hd).le)
    (div_le_div_of_nonneg_left ht hpos hd) _) (abs_nonneg _)) hu

def mix (j : ℕ) (t a : ℝ) (u : Fin n → ℝ) (x : Cube n) (s : ℝ) :=
  T t (fun y => heat j t (t^2 * lin u x - a) s (s * W₀ t u x y)) x

def mixD (j : ℕ) (t a : ℝ) (u : Fin n → ℝ) (x : Cube n) (s : ℝ) :=
  T t (fun y => W₀ t u x y * heat (j+1) t (t^2 * lin u x - a) s (s * W₀ t u x y)) x -
    s * (1-t^2) * mix (j+2) t a u x s

theorem mix_deriv (j : ℕ) (a : ℝ) (u : Fin n → ℝ) (x : Cube n)
    (ht : t^2 < 1) (hs : |s| ≤ 1) :
    HasDerivAt (mix j t a u x) (mixD j t a u x s) s := by
  obtain ⟨hpos, hd⟩ := heatDen_lower ht hs
  rw [mixD, mix, ← T_mul, ← T_sub]
  unfold mix T Ex
  apply HasDerivAt.div_const
  refine HasDerivAt.fun_sum fun y _ => ?_
  exact (heat_path j t _ s _ (hpos.trans_le hd)).const_mul _

theorem mix_one (t a : ℝ) (u : Fin n → ℝ) (x : Cube n) :
    mix 0 t a u x 1 = T t (fun y => H t a (lin u y)) x := by
  unfold mix
  congr 2
  funext y
  simp only [heat, pow_zero, one_mul, iteratedDeriv_zero, H, W₀, heatDen, one_pow,
    sub_self, mul_zero, add_zero]
  congr 2
  ring

theorem mix_zero_scaled (j : ℕ) (t a : ℝ) (u : Fin n → ℝ) (x : Cube n) :
    t^j * mix j t a u x 0 = iteratedDeriv j (H (t^2) a) (lin u x) := by
  have he : heatDen t 0 = √(1-(t^2)^2) := by unfold heatDen; congr 1; ring
  simp only [mix, zero_mul, T_const, heat, he, mul_zero, add_zero, H_spatial]
  rw [← mul_assoc, ← mul_pow]
  congr 2
  ring

theorem mix_zero (t a : ℝ) (u : Fin n → ℝ) (x : Cube n) :
    mix 0 t a u x 0 = H (t^2) a (lin u x) := by
  simpa only [pow_zero, one_mul, iteratedDeriv_zero] using mix_zero_scaled 0 t a u x

theorem mix_zero_deriv (j : ℕ) (ht : 0 < t) (a : ℝ) (u : Fin n → ℝ) (x : Cube n) :
    mix j t a u x 0 = iteratedDeriv j (H (t^2) a) (lin u x) / t^j := by
  rw [eq_div_iff (by positivity), mul_comm, mix_zero_scaled]

end
end Halfspace.Noise
