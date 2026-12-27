import Noise.SmoothEEnvelope

/-! Separate lower bounds for the main term. The compact frequency interval
gives a uniform saving. The Taylor lower bound on the light set retains its
sharp quadratic Gaussian moment. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {n : ℕ → ℕ} (s : EndSeq n)

theorem integral_saving (m : ℕ) :
    exp (-2) / 400 * s.ell m ≤ ∫ z in Set.Ioi (0 : ℝ), jE s m z := by
  let c := exp (-2) / 400 * s.ell m
  have hc : 0 ≤ c := mul_nonneg (by positivity) (s.ell_pos m).le
  have hB : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun _ hz => one_pos.trans hz.1
  have hi := jE_int s m
  have he (z : ℝ) (hz : z ∈ Set.Ioc (1 : ℝ) 2) : c ≤ jE s m z := by
    have hz0 : 0 < z := hB hz
    rw [jE, le_div_iff₀ (by positivity)]
    calc
      _ ≤ c * 4 := by gcongr; nlinarith [hz.2]
      _ = exp (-2) * (1 / 100 * s.ell m) := by unfold c; ring
      _ ≤ _ := mul_le_mul (exp_le_exp.mpr (by nlinarith [hz.2]))
        (endJ_lower (s.a m) (s.d_pos m) hz.1.le)
        (mul_nonneg (by norm_num) (s.ell_pos m).le) (exp_pos _).le
  have hnn (z : ℝ) : 0 ≤ jE s m z :=
    div_nonneg (mul_nonneg (exp_pos _).le (endJ_nonneg _ _ _)) (sq_nonneg _)
  calc
    _ = ∫ _z in Set.Ioc (1 : ℝ) 2, c := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1:ℝ) ≤ 2),
        smul_eq_mul]
      unfold c; ring
    _ ≤ ∫ z in Set.Ioc (1 : ℝ) 2, jE s m z := setIntegral_mono_on
      (integrableOn_const (by simp)) (hi.mono_set hB) measurableSet_Ioc he
    _ ≤ _ := setIntegral_mono_set hi (Eventually.of_forall hnn) (Eventually.of_forall hB)

theorem main_saving (m : ℕ) :
    2 * k0 * endSaving * s.scale m ≤ s.mainTerm m := by
  unfold endSaving EndSeq.scale EndSeq.mainTerm
  have hk := k0_pos
  have hd := s.d_pos m
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (integral_saving s m)
    (by positivity : 0 ≤ 2 * k0 * (2 / π) * s.d m))

theorem light_bit {a d e : ℝ} (hd : 0 < d) (he : a ^ 2 ≤ d ^ 2 * e) (z : ℝ) :
    (z ^ 4 / 24 - e * z ^ 6 / 720) * a ^ 4 / d ^ 4 ≤ R4 (z * a / d) := by
  have h : (z * a / d) ^ 6 ≤ e * z ^ 6 * a ^ 4 / d ^ 4 := by
    field_simp
    linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ z ^ 6 * a ^ 4 by positivity)]
  calc
    _ = (z * a / d) ^ 4 / 24 - (e * z ^ 6 * a ^ 4 / d ^ 4) / 720 := by field_simp
    _ ≤ _ := by unfold R4; linarith [cos_lower6 (z * a / d)]

theorem endJ_light (m : ℕ) (z : ℝ) :
    (z ^ 4 / 24 - √(s.ell m) * z ^ 6 / 720) * s.L m / s.d m ^ 2 ≤
      endJ (s.a m) (s.d m) z := by
  have hd := s.d_pos m
  rw [endJ]
  let c := z ^ 4 / 24 - √(s.ell m) * z ^ 6 / 720
  calc
    _ = s.d m ^ 2 * ∑ i ∈ s.light m, c * s.a m i ^ 4 / s.d m ^ 4 := by
      rw [← sum_div, ← mul_sum, EndSeq.L]
      change c * _ / _ = _
      field_simp
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((sum_le_sum ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => R4_nonneg _))) (sq_nonneg _)
      intro i hi
      have h := (mem_filter.mp hi).2
      have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, s.lightCut_sq] at h'
      exact light_bit hd h' z

def lightModel (m : ℕ) (z : ℝ) :=
  s.L m / s.d m ^ 2 * (1 / 24 * (z ^ 2 * exp (-z ^ 2 / 2)) -
    √(s.ell m) / 720 * (z ^ 4 * exp (-z ^ 2 / 2)))

theorem light_minorant (m : ℕ) (z : ℝ) (hz : 0 < z) :
    lightModel s m z ≤ jE s m z := by
  have h := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (endJ_light s m z) (exp_pos (-z ^ 2 / 2)).le) (sq_nonneg z)
  refine le_trans (le_of_eq ?_) h
  have hd := s.d_pos m
  unfold lightModel
  field_simp

def fourthIntegral := ∫ z in Set.Ioi (0 : ℝ), z ^ 4 * exp (-z ^ 2 / 2)

theorem integral_light (m : ℕ) :
    s.L m / s.d m ^ 2 * (1 / 24 * √(π / 2) - √(s.ell m) / 720 * fourthIntegral) ≤
      ∫ z in Set.Ioi (0 : ℝ), jE s m z := by
  have hi := (pow_gauss_integrable 2).const_mul (1 / 24 : ℝ)
  have hj := (pow_gauss_integrable 4).const_mul (√(s.ell m) / 720)
  have hm : IntegrableOn (lightModel s m) (Set.Ioi 0) :=
    (hi.sub hj).const_mul _
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on hm (jE_int s m)
    measurableSet_Ioi (fun z hz => light_minorant s m z hz))
  unfold lightModel fourthIntegral
  rw [integral_const_mul, integral_sub hi hj, integral_const_mul, integral_const_mul, sq_gauss_int]

def lossFactor := 2 * k0 * (2 / π) / 720 * fourthIntegral

theorem main_light (m : ℕ) :
    (2 / π) * s.L m / (12 * s.d m) - lossFactor * √(s.ell m) * s.scale m ≤ s.mainTerm m := by
  have hd := s.d_pos m
  have hk := k0_pos
  have he := s.ell_pos m
  have hf : 0 ≤ fourthIntegral := integral_nonneg fun z => by positivity
  have h : s.L m / s.d m ≤ s.scale m := by
    rw [div_le_iff₀ hd]
    refine (s.L_le m).trans_eq ?_
    rw [s.b_sq, EndSeq.scale]
    ring
  have hk' : k0 * √(π / 2) = 1 := by
    rw [k0, ← sqrt_mul (by positivity), show 2 / π * (π / 2) = 1 by field_simp, sqrt_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_light s m)
    (by positivity : 0 ≤ 2 * k0 * (2 / π) * s.d m))
  have hc : 0 ≤ lossFactor * √(s.ell m) := by unfold lossFactor; positivity
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left h hc) _).trans_eq ?_
  unfold lossFactor
  field_simp
  linear_combination (s.L m * 17280) * hk'.symm

end
end Halfspace.Noise.Smoothing
