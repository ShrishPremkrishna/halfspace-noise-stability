import Noise.RoundWeighted
import Noise.SmoothCosine

/-! Outside the smoothing band the transform of the weighted residual is exactly −2/t². -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory
open Smoothing (cosine cosine_cont cosine_inverse mul_cos_int mul_sin_int even_integral)
noncomputable section
variable (q : EndCut)

lemma kernel_even (x : ℝ) : q.k (-x) = q.k x := by
  have h := (q.deriv (-x)).comp x (hasDerivAt_id' x).neg
  have h' : HasDerivAt (fun y => -q.g y) (2 * q.k (-x) * -1) x := by
    simpa only [Function.comp_def, q.odd] using h
  linarith [h'.unique (q.deriv x).neg]

lemma kernel_first_int : Integrable fun x => x * q.k x :=
  (decay_weighted q.k_tail).int (continuous_id'.mul q.k_cont)

lemma kernel_cos {t : ℝ} (ht : 1 / 100 < |t|) :
    (∫ x in Set.Ioi (0 : ℝ), q.k x * cos (t * x)) = 0 := by
  have e := q.spectrum t ht
  rw [Smoothing.cosine_angular (kernel_even q) ((decay_k q).int q.k_cont), Complex.ofReal_eq_zero,
    cosine, even_integral (f := fun x => q.k x * cos (t * x))
      (by intro x; rw [kernel_even, mul_neg, cos_neg])] at e
  linarith

lemma kernel_sin {t : ℝ} (ht : 1 / 100 < |t|) :
    (∫ x in Set.Ioi (0 : ℝ), x * q.k x * sin (t * x)) = 0 := by
  let f := fun x => x * q.k x
  have h (x : ℝ) : (f x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ↑(f x * cos (t * x)) - ↑(f x * sin (t * x)) * Complex.I := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
    push_cast; ring
  have e : (∫ x, (f x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0 :=
    q.spectrum_first t ht
  simp only [h] at e
  have h₁ : Integrable (fun x => (↑(f x * cos (t * x)) : ℂ)) := (mul_cos_int (kernel_first_int q) t).ofReal
  have h₂ : Integrable (fun x => (↑(f x * sin (t * x)) : ℂ)) := (mul_sin_int (kernel_first_int q) t).ofReal
  rw [integral_sub h₁ (h₂.mul_const Complex.I), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, sub_eq_zero] at e
  replace e := congrArg Complex.im e
  simp only [Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, f] at e
  rw [even_integral (f := fun x => x * q.k x * sin (t * x))
    (by intro x; rw [kernel_even, mul_neg, sin_neg, neg_mul, neg_mul_neg])] at e
  linarith

lemma Decay.zero {f : ℝ → ℝ} (hf : Decay f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := hf
  refine squeeze_zero_norm' ?_ (tendsto_pow_atTop (α := ℝ) two_ne_zero |>.const_div_atTop C)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [norm_eq_abs, le_div_iff₀ (by positivity)]
  linarith [h x, abs_nonneg (f x)]

lemma residual_int : Integrable (residual q) := by
  obtain ⟨C,_,h⟩ := decay_res q
  refine (integrable_inv_one_add_sq.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (sign_meas.sub (g_cont q).measurable).aestronglyMeasurable
  · rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h x

lemma residual_sine {t : ℝ} (ht : 1 / 100 < |t|) :
    t * (∫ x in Set.Ioi (0 : ℝ), residual q x * sin (t * x)) = 1 := by
  let u := residual q
  let v := fun x => cos (t * x)
  have h0 : Tendsto (u * v) (𝓝[>] 0) (𝓝 1) := by
    have hz : q.g 0 = 0 := by have := q.odd 0; rw [neg_zero] at this; linarith
    have h : Continuous (fun x => (1 - q.g x) * v x) := by have := g_cont q; unfold v; fun_prop
    have h' := (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
    rw [ContinuousWithinAt, show (1 - q.g 0) * v 0 = 1 by simp [v,hz]] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Pi.mul_apply,u,residual,Real.sign_of_pos (show 0 < x from hx)]
  have hinf : Tendsto (u * v) atTop (𝓝 0) := (decay_res q).zero.zero_mul_isBoundedUnder_le
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun x => by simp only [Function.comp_apply, norm_eq_abs]; exact abs_cos_le_one _⟩
  have hd (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) : HasDerivAt u (-2 * q.k x) x :=
    ((sign_deriv (ne_of_gt hx)).sub (q.deriv x)).congr_deriv (by ring)
  have hv (x : ℝ) (_ : x ∈ Set.Ioi (0 : ℝ)) : HasDerivAt v (-t * sin (t*x)) x :=
    ((hasDerivAt_id' x).const_mul t).cos.congr_deriv (by ring)
  have e := integral_Ioi_mul_deriv_eq_deriv_mul hd hv (by
    simp only [Pi.mul_def, u, mul_left_comm (residual q _) (-t)]
    exact ((mul_sin_int (residual_int q) t).const_mul _).integrableOn) (by
    simp only [Pi.mul_def, v, mul_assoc]
    exact ((mul_cos_int ((decay_k q).int q.k_cont) t).const_mul _).integrableOn) h0 hinf
  simp only [u, v, mul_left_comm (residual q _) (-t), mul_assoc (-2 : ℝ),
    integral_const_mul, kernel_cos q ht] at e
  linarith

lemma weighted_even (x : ℝ) : weighted q (-x) = weighted q x := by
  rw [weighted_eq, weighted_eq, abs_neg, q.odd, neg_mul_neg]

lemma weighted_int : Integrable (weighted q) := (decay_w q).int (weighted_cont q)

lemma weighted_spectrum {t : ℝ} (ht : 1 / 100 < |t|) :
    t ^ 2 * cosine (weighted q) t = -2 := by
  let v := fun x => sin (t * x)
  have h0 : Tendsto (weighted q * v) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (weighted q * v) := (weighted_cont q).mul (by unfold v; fun_prop)
    have e := (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
    simpa only [ContinuousWithinAt, Pi.mul_apply, v, mul_zero, sin_zero] using e
  have hinf : Tendsto (weighted q * v) atTop (𝓝 0) := (decay_w q).zero.zero_mul_isBoundedUnder_le
    ⟨1, eventually_map.mpr <| Eventually.of_forall fun x => by simp only [Function.comp_apply, norm_eq_abs]; exact abs_sin_le_one _⟩
  have hd (x : ℝ) (hx : x ∈ Set.Ioi (0 : ℝ)) :
      HasDerivAt (weighted q) (residual q x - 2 * (x * q.k x)) x := by
    have h := W₀_deriv q 1 (ne_of_gt (show 0 < x from hx))
    rw [funext (W₀_scale q zero_lt_one)] at h
    simp only [D₀,slope,one_mul,mul_one,inv_one] at h
    refine h.congr_deriv ?_
    unfold residual; ring
  have hv (x : ℝ) (_ : x ∈ Set.Ioi (0 : ℝ)) : HasDerivAt v (t * cos (t*x)) x :=
    ((hasDerivAt_id' x).const_mul t).sin.congr_deriv (by ring)
  have h1 := (mul_sin_int (residual_int q) t).integrableOn (s := Set.Ioi (0 : ℝ))
  have h2 := ((mul_sin_int (kernel_first_int q) t).const_mul 2).integrableOn (s := Set.Ioi (0 : ℝ))
  have e := integral_Ioi_mul_deriv_eq_deriv_mul hd hv (by
    simp only [Pi.mul_def, mul_left_comm (weighted q _) t]
    exact ((mul_cos_int (weighted_int q) t).const_mul _).integrableOn) (by
    simp only [Pi.mul_def, v, sub_mul, mul_assoc (2 : ℝ)]
    exact h1.sub h2) h0 hinf
  simp only [v, mul_left_comm (weighted q _) t, sub_mul, mul_assoc (2 : ℝ)] at e
  rw [integral_const_mul, integral_sub h1 h2, integral_const_mul, kernel_sin q ht] at e
  rw [cosine, even_integral (f := fun x => weighted q x * cos (t * x))
    (by intro x; rw [weighted_even, mul_neg, cos_neg])]
  linarith [congrArg (t * ·) e, residual_sine q ht]

end
end Halfspace.Noise.Round
