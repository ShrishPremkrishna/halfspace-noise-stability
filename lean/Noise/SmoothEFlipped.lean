import Noise.SmoothEDominated
import Noise.SmoothTransfer

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {N : ℕ} {n : ℕ → ℕ}

def maskCF (a : Fin N → ℝ) (d t : ℝ) := ∏ i, (1 - d^2 * (1 - cos (t * a i)))

theorem maskCF_apply (a : Fin N → ℝ) (d t : ℝ) :
    maskCF a d t = ∑ I : Cube N, maskWeight d I * cf (maskVec a I) t := by
  simpa only [sparseMean, end_ex_cos, maskCF, cf] using (sparse_cos a d t).symm

theorem synth_sparse (a : Fin N → ℝ) (d : ℝ) {b : ℝ} (hb : 0 < b) {A : ℝ → ℝ}
    (h : Band b A) :
    sparseMean a d (fun v => -1 + synth A v) =
      -1 + 1/π * ∫ t in Set.Ioi (0 : ℝ), A t * maskCF a d t := by
  simp only [sparseMean, Ex_add, Ex_const, synth_ex h, mul_add, sum_add_distrib, ← sum_mul,
    maskWeight_total, one_mul]
  have hi (I : Cube N) : IntegrableOn
      (fun t => maskWeight d I * (A t * cf (maskVec a I) t)) (Set.Ioi 0) :=
    (h.test hb (f := cf (maskVec a I)) (by unfold cf; fun_prop)).const_mul _
  simp only [maskCF_apply, mul_sum, mul_left_comm (A _) (maskWeight _ _),
    integral_finsetSum _ (fun I _ => hi I), integral_const_mul, mul_left_comm (maskWeight _ _) (1/π)]

def numeratorE (s : EndSeq n) (m : ℕ) (t : ℝ) :=
  avgSpec (s.b m) (s.p m) 0 t * (maskCF (s.a m) (s.d m) t - exp (-(t*s.d m)^2/2))

theorem numeratorE_int (hs : AveragedSpectrum) (s : EndSeq n) (m : ℕ) :
    IntegrableOn (numeratorE s m) (Set.Ioi 0) := by
  have ha := hs.band _ _ (s.b_pos m) (by linarith [end_p_pos s m] : 0 < s.p m) 0 (Or.inl rfl)
  exact ha.test (s.b_pos m) (f := fun t => maskCF (s.a m) (s.d m) t - exp (-(t*s.d m)^2/2))
    (by unfold maskCF; fun_prop)

theorem numeratorE_eval (hs : AveragedSpectrum) (s : EndSeq n) (m : ℕ) :
    sparseF s m - normalF s m = 1/π * ∫ t in Set.Ioi (0 : ℝ), numeratorE s m t := by
  have hb := s.b_pos m
  have hp : 0 < s.p m := by linarith [end_p_pos s m]
  have ha := hs.band _ _ hb hp 0 (Or.inl rfl)
  have hh := synth_gauss ha (s.d m) 0
  have hh' (x : ℝ) : synth (avgSpec (s.b m) (s.p m) 0) (s.d m * x) =
      F (s.b m) (s.p m) 0 (s.d m * x) + 1 := by rw [hs.zero _ _ hb hp]; ring
  have hi : Integrable (fun x => F (s.b m) (s.p m) 0 (s.d m*x) * gd 0 x) := by
    have hc : Continuous (fun z : ℝ × ℝ => pair (s.b m) (√(s.p m)*z.2) (s.d m*z.1)*gd 0 z.2) :=
      by unfold pair; fun_prop
    have hm : Measurable (fun x => F (s.b m) (s.p m) 0 (s.d m*x)) :=
      hc.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.mono' ((gd_int 0).abs.const_mul (M^2 * gn 0))
      (hm.mul (gd_cont 0).measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (F_bound _ _ _ _) (abs_nonneg _)
  simp only [hh', add_mul, one_mul, integral_add hi (gd_int 0), cosine, gd0_cos] at hh
  simp only [gd_zero, phi_total] at hh
  change normalF s m + 1 = _ at hh
  have hsparse : sparseF s m = -1 + 1/π * ∫ t in Set.Ioi (0 : ℝ),
      avgSpec (s.b m) (s.p m) 0 t * maskCF (s.a m) (s.d m) t := by
    rw [sparseF, show F (s.b m) (s.p m) 0 = _ from funext (hs.zero _ _ hb hp)]
    exact synth_sparse _ _ hb ha
  have h1 := ha.test hb (f := maskCF (s.a m) (s.d m)) (by unfold maskCF; fun_prop)
  have h2 := ha.test hb (f := fun t => exp (-(t*s.d m)^2/2)) (by fun_prop)
  simp only [numeratorE, mul_sub, integral_sub h1 h2]
  linarith

theorem flip_rescale (hs : AveragedSpectrum) (s : EndSeq n) (m : ℕ) :
    IntegrableOn (fun z => coeffE s m z * diffE s m z) (Set.Ioi 0) ∧
    sparseF s m - normalF s m =
      s.d m / π * ∫ z in Set.Ioi (0 : ℝ), coeffE s m z * diffE s m z := by
  have hd := s.d_pos m
  have e (z : ℝ) : coeffE s m z * diffE s m z =
      (s.d m ^ 2)⁻¹ * numeratorE s m (z * (s.d m)⁻¹) := by
    by_cases hz : z = 0
    · simp [hz, coeffE, numeratorE, maskCF]
    rw [← div_eq_mul_inv, numeratorE, div_mul_cancel₀ _ hd.ne']
    have h : maskCF (s.a m) (s.d m) (z / s.d m) = sparseCF (s.a m) (s.d m) z := by
      simp only [maskCF, sparseCF, div_mul_eq_mul_div]
    rw [h, coeffE, diffE]
    field_simp
  simp only [e]
  have hi := (integrableOn_Ioi_comp_mul_right_iff (numeratorE s m) 0 (inv_pos.mpr hd)).mpr
    (by rw [zero_mul]; exact numeratorE_int hs s m)
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_comp_mul_right_Ioi _ _ (inv_pos.mpr hd), zero_mul,
    smul_eq_mul, numeratorE_eval hs]
  field_simp

theorem flipped_comparison (hs : AveragedSpectrum) : FlippedComparison := by
  intro n s
  have h := (remE_zero hs s).const_mul (1/π)
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  obtain ⟨hi, he⟩ := flip_rescale hs s m
  have hd := s.d_pos m
  have hl := s.ell_pos m
  have hj : IntegrableOn (fun z => 4*k0*jE s m z) (Set.Ioi 0) :=
    (jE_int s m).const_mul _
  simp only [remE, integral_div, integral_sub hi hj, integral_const_mul, he, EndSeq.scale]
  change _ = (_ - 2*k0*(2/π)*s.d m * ∫ z in Set.Ioi (0 : ℝ), jE s m z) / _
  field_simp
  ring
end
end Halfspace.Noise.Smoothing
