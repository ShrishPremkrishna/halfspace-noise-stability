import Noise.SmoothGauss
import Noise.GaussJump

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {b w : ℝ}

theorem avg_majorant (hs : SliceBounds) (hb : 0 < b) (w : ℝ) (j : ℕ) :
    ∃ H : ℝ → ℝ, Integrable H ∧ ∀ x t, |spec b (√w * x) t * gd j x| ≤ H x := by
  obtain ⟨C, _, h⟩ := hs.loss
  refine ⟨fun x => C * (b + |√w * x|) * |gd j x|, ?_, fun x t => ?_⟩
  · simp only [abs_mul, abs_of_nonneg (sqrt_nonneg w), mul_assoc, add_mul]
    have hi := (int_lin_gd j).abs
    simp only [abs_mul] at hi
    exact (((gd_int j).abs.const_mul b).add (hi.const_mul √w)).const_mul C
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    obtain ⟨hi, hle⟩ := h b hb (√w * x)
    refine abs_integral_le_integral_abs.trans (le_trans ?_ hle)
    refine integral_mono (mul_cos_int hi t).abs hi.abs fun u => ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem spec_joint_meas (b w : ℝ) : Measurable (fun z : ℝ × ℝ => spec b (√w * z.1) z.2) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      slice b (√w * z.1.1) z.2 * cos (z.1.2 * z.2)) := by unfold slice pair; fun_prop
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

theorem avg_support (hs : SliceBounds) (hb : 0 < b) (w : ℝ) (j : ℕ) (t : ℝ)
    (ht : 1 / 50 < b * |t|) : avgSpec b w j t = 0 := by
  simp only [avgSpec, fun v => (hs.band b hb v).support t ht, zero_mul, integral_zero, neg_zero]

theorem avg_band (hs : SliceBounds) (hb : 0 < b) (w : ℝ) (j : ℕ) : Band b (avgSpec b w j) := by
  obtain ⟨H, hi, h⟩ := avg_majorant hs hb w j
  have hm (t : ℝ) : Measurable (fun x => spec b (√w * x) t * gd j x) :=
    ((spec_joint_meas b w).comp (measurable_id.prodMk measurable_const)).mul (gd_cont j).measurable
  have hc : Continuous (avgSpec b w j) := by
    unfold avgSpec
    apply Continuous.neg
    refine continuous_iff_continuousAt.mpr fun t => ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun s x => spec b (√w * x) s * gd j x) H
      (Eventually.of_forall fun s => (hm s).aestronglyMeasurable)
      (Eventually.of_forall fun s => Eventually.of_forall fun x => h x s) hi ?_
    exact Eventually.of_forall fun x => ((hs.band b hb _).cont.continuousAt.mul continuousAt_const)
  refine ⟨hc, avg_support hs hb w j, hc.integrable_of_hasCompactSupport ?_⟩
  apply HasCompactSupport.intro (isCompact_Icc (a := -(1/50/b)) (b := 1/50/b))
  intro t ht
  exact avg_support hs hb w j t ((div_lt_iff₀' hb).mp (lt_of_not_ge fun h' => ht (abs_le.mp h')))

theorem avg_swap (hs : SliceBounds) (hb : 0 < b) (w : ℝ) (j : ℕ) (v : ℝ) :
    (∫ x, synth (spec b (√w * x)) v * gd j x) = -synth (avgSpec b w j) v := by
  obtain ⟨H, hi, h⟩ := avg_majorant hs hb w j
  let U (x t : ℝ) := spec b (√w * x) t * gd j x * cos (t*v)
  let T := Set.Icc (-(1/50/b)) (1/50/b)
  have ht : Integrable (T.indicator (fun _ => (1:ℝ))) (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_const (s := T) (μ := volume) (C := (1:ℝ)) (by simp [T])).integrable_indicator
      measurableSet_Icc).integrableOn
  have hu : Integrable (Function.uncurry U) (volume.prod (volume.restrict (Set.Ioi 0))) := by
    have hm : Measurable (Function.uncurry U) :=
      ((spec_joint_meas b w).mul ((gd_cont j).measurable.comp measurable_fst)).mul (by fun_prop)
    refine (hi.mul_prod ht).mono' hm.aestronglyMeasurable (Eventually.of_forall ?_)
    rintro ⟨x,t⟩
    change ‖spec b (√w*x) t * gd j x * cos (t*v)‖ ≤ H x * T.indicator (fun _ => (1:ℝ)) t
    by_cases hh : t ∈ T
    · rw [Set.indicator_of_mem hh, mul_one, norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (h x t)
    · have he : 1 / 50 < b * |t| :=
        (div_lt_iff₀' hb).mp (lt_of_not_ge fun h' => hh (abs_le.mp h'))
      rw [Set.indicator_of_notMem hh, (hs.band b hb _).support _ he]
      simp
  have e := integral_integral_swap hu
  have hl (x : ℝ) : (∫ t in Set.Ioi (0 : ℝ), U x t) =
      (∫ t in Set.Ioi (0 : ℝ), spec b (√w*x) t * cos (t*v)) * gd j x := by
    simp only [U, mul_right_comm _ (gd j x), integral_mul_const]
  have hr (t : ℝ) : (∫ x, U x t) = -(avgSpec b w j t * cos (t*v)) := by
    simp only [U, integral_mul_const, avgSpec, neg_mul, neg_neg]
  simp only [hl, hr, integral_neg] at e
  simp only [synth, mul_assoc (1 / π), integral_const_mul, e, mul_neg]

theorem avg_formula (hs : SliceBounds) (hb : 0 < b) (w : ℝ) (j : ℕ) (v : ℝ) :
    F b w j v = -(∫ x, gd j x) + synth (avgSpec b w j) v := by
  have h (x : ℝ) : synth (spec b (√w * x)) v = -pair b (√w * x) v - 1 := by
    rw [← pair_swap, hs.inversion b hb v (√w * x)]; ring
  have hi := int_mul_gd (f := fun x => pair b (√w*x) v) (by unfold pair; fun_prop)
    (fun _ => pair_bound _ _ _) j
  have e := avg_swap hs hb w j v
  have hneg : Integrable (fun x => -(pair b (√w*x) v * gd j x)) := hi.neg
  simp only [h, sub_mul, one_mul, neg_mul, integral_sub hneg (gd_int j), integral_neg] at e
  unfold F
  linarith
end
end Halfspace.Noise.Smoothing
