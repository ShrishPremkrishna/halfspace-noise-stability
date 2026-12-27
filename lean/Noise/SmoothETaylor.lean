import Noise.SmoothERotate
import Noise.ResampleTaylor
import Noise.Rotate

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {b r : ℝ}

def cubicC := 1 + 2 * gn 3 + M * gn 1 + M * gn 3

theorem gn_nonneg (j : ℕ) : 0 ≤ gn j := by unfold gn; positivity

theorem cubicC_pos : 0 < cubicC := by
  have := M_pos
  unfold cubicC gn
  positivity

structure LinearApprox (r : ℝ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bound : ∀ x, |f x| ≤ M
  cubic : ∃ c : ℝ, |c| ≤ cubicC ∧ ∀ x, |f x - slope r * x * c| ≤ cubicC * |slope r * x|^3

theorem translate_bound {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ M) (j : ℕ) (z : ℝ) :
    |translateG f j z| ≤ M * gn j := by
  rw [translateG, gn, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((gd_int j).abs.const_mul _) ?_)
  filter_upwards with x
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _) (abs_nonneg _)

theorem translate_odd_zero {f : ℝ → ℝ} (ho : ∀ x, f (-x) = -f x)
    (j : ℕ) (he : ∀ x, gd j (-x) = gd j x) : translateG f j 0 = 0 := by
  have h := integral_neg_eq_self (fun x => f x * gd j x) volume
  simp only [ho, he, neg_mul, integral_neg] at h
  simp only [translateG, add_zero]
  linarith

theorem smCond_linear (hr : r ^ 2 < 1) (b : ℝ) : LinearApprox r (smCond r b) := by
  let σ := √(1-r^2)
  let f (x : ℝ) := g (σ*x / b)
  let f' (x : ℝ) := 2 * k (σ*x/b) * (σ/b)
  have hσ : 0 < σ := sqrt_pos.mpr (sub_pos.mpr hr)
  have hf (x) : |f x| ≤ M := g_bound _
  have hd (x) : HasDerivAt f (f' x) x := by
    have h := (((hasDerivAt_id' x).const_mul σ).div_const b)
    rw [mul_one] at h
    exact (g_deriv _).comp x h
  obtain ⟨C,hC⟩ := k_unif
  have hf' (x) : |f' x| ≤ 2*C*|σ/b| := by
    unfold f'
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) zero_le_two) (abs_nonneg _)
  have ht := translateG_deriv hd (by unfold f'; fun_prop) hf hf'
  have e (x : ℝ) : smCond r b x = translateG f 0 (slope r * x) := by
    rw [smCond, gKernel_integral hr]
    have he (z : ℝ) : f (z + slope r * x) = gs b (√(1-r^2)*z+r*x) := by
      have hs : slope r = r / σ := rfl
      rw [hs]
      change g (σ * (z + r/σ*x) / b) = g ((σ*z+r*x) / b)
      rw [show σ * (z + r/σ*x) = σ*z+r*x by field_simp]
    simp only [Eg, translateG, he, gd_zero]
  have ho (x) : f (-x) = -f x := by simp only [f, mul_neg, neg_div, odd]
  have hg : 0 ≤ M * gn 3 := mul_nonneg M_pos.le (gn_nonneg _)
  have hg' : 0 ≤ M * gn 1 := mul_nonneg M_pos.le (gn_nonneg _)
  constructor
  · have hct : Continuous (translateG f 0) :=
      continuous_iff_continuousAt.mpr fun x => (ht 0 x).continuousAt
    rw [funext e]
    exact hct.comp (continuous_const.mul continuous_id')
  · intro x
    rw [e]
    have h0 : gn 0 = 1 := by simp only [gn, gd_zero, abs_of_pos (phi_pos _), phi_total]
    simpa only [h0, mul_one] using translate_bound hf 0 (slope r*x)
  refine ⟨-translateG f 1 0, ?_, fun x => ?_⟩
  · rw [abs_neg]
    exact (translate_bound hf 1 0).trans (by unfold cubicC; linarith [gn_nonneg 3])
  have he : ∀ x, HasDerivAt (fun y => -translateG f 1 y) (translateG f 2 x) x :=
    fun x => (ht 1 x).neg.congr_deriv (neg_neg _)
  have hh := taylor2 hg (ht 0) he (ht 2)
    (fun z => by rw [abs_neg]; exact translate_bound hf 3 z) 0 (slope r*x)
  have h0 := translate_odd_zero ho 0 (by simp [phi_neg])
  have h2 := translate_odd_zero ho 2 (by simp [gd_two, phi_neg])
  simp only [h0,h2,zero_add,mul_zero,add_zero] at hh
  rw [e]
  exact hh.trans (mul_le_mul_of_nonneg_right (by unfold cubicC; linarith [gn_nonneg 3]) (by positivity))

theorem H_linear (r : ℝ) : LinearApprox r (H r 0) := by
  have h3 : 0 ≤ M * gn 3 := mul_nonneg M_pos.le (gn_nonneg _)
  have h1 : 0 ≤ M * gn 1 := mul_nonneg M_pos.le (gn_nonneg _)
  have he (x : ℝ) : H r 0 x = Q1 (slope r * x) := by rw [H, slope, sub_zero, div_mul_eq_mul_div]
  constructor
  · have hct : Continuous Q1 := continuous_iff_continuousAt.mpr fun x => (Q1_deriv x).continuousAt
    rw [funext he]
    exact hct.comp (continuous_const.mul continuous_id')
  · exact fun x => (H_bound r 0 x).trans M_ge
  refine ⟨2 * phi 0, ?_, fun x => ?_⟩
  · rw [show 2 * phi 0 = k0 by simp [phi]; ring, abs_of_pos k0_pos]
    exact k0_bounds.2.trans (by unfold cubicC; linarith [gn_nonneg 3])
  have h (x) : HasDerivAt (fun y => 2 * phi y) (2 * gd 1 x) x := by
    simpa only [gd_zero] using! (gd_deriv 0 x).const_mul 2
  have h' (x) : HasDerivAt (fun y => 2 * gd 1 y) (2 * gd 2 x) x := (gd_deriv 1 x).const_mul 2
  have hb (x : ℝ) : |2 * gd 2 x| ≤ cubicC := by
    rw [abs_mul, abs_of_pos zero_lt_two]
    refine (mul_le_mul_of_nonneg_left (gd_bound _ _) zero_le_two).trans ?_
    change 2 * gn 3 ≤ _
    unfold cubicC; linarith
  rw [he]
  simpa only [zero_add, Q1_zero, gd_one, neg_zero, zero_mul, mul_zero, add_zero] using
    taylor2 cubicC_pos.le Q1_deriv_phi h h' hb 0 (slope r*x)
end
end Halfspace.Noise.Smoothing
