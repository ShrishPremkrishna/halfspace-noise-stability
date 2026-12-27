import Noise.SmoothEResidual

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {n : ℕ → ℕ}

theorem smooth_err_diff (s : EndSeq n) (m : ℕ) {f : ℝ → ℝ} (hf : LinearApprox (s.r m) f) :
    |Eg (fun x => Real.sign x * f x) - Eg (fun x => gs (s.b m) x * f x)| ≤
      errC * s.b m ^ 4 / s.d m ^ 3 := by
  have h1 : Integrable (fun x => Real.sign x * f x * phi x) := by
    simp only [mul_assoc]
    apply sign_integrable
    simpa only [gd_zero] using int_mul_gd hf.cont hf.bound 0
  have h2 : Integrable (fun x => gs (s.b m) x * f x * phi x) := by
    simpa only [gd_zero, Pi.mul_apply] using int_mul_gd ((gs_cont (s.b m)).mul hf.cont)
      (B := M * M) (fun x => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (gs_bound _ _) (hf.bound _) (abs_nonneg _) M_pos.le) 0
  simpa only [Eg, sub_mul, integral_sub h1 h2] using smooth_err s m hf

theorem normalF_bound (s : EndSeq n) (m : ℕ) :
    |normalF s m - G (s.r m)| ≤ 2 * (errC * s.b m ^ 4 / s.d m ^ 3) := by
  obtain ⟨hr,hr',h2⟩ := end_r_range s m
  have hs := smooth_err_diff s m (smCond_linear h2 (s.b m))
  rw [smooth_cross h2, ← rotate_mean s m] at hs
  have ht := smooth_err_diff s m (H_linear (s.r m))
  have he : Eg (fun x => Real.sign x * H (s.r m) 0 x) = G (s.r m) := by
    simpa only [signCurve, sub_zero] using sign_arcsin (s.r m) hr.le hr'
  rw [he] at ht
  rw [abs_sub_comm, two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ht hs)

theorem gaussian_comparison : GaussianComparison := by
  intro n s
  have ht : Tendsto (fun m => 2 * errC * s.ell m) atTop (𝓝 0) := by
    simpa using s.ell_zero.const_mul (2 * errC)
  refine squeeze_zero_norm (fun m => ?_) ht
  have hd := s.d_pos m
  have he := s.ell_pos m
  rw [norm_eq_abs, abs_div, abs_of_pos (s.scale_pos m)]
  refine (div_le_div_of_nonneg_right (normalF_bound s m) (s.scale_pos m).le).trans_eq ?_
  rw [show s.b m ^ 4 = (s.b m ^ 2)^2 by ring, s.b_sq, EndSeq.scale]
  field_simp
end
end Halfspace.Noise.Smoothing
