import Noise.SmoothETaylor
import Noise.EndConcentration

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {n : ℕ → ℕ} {r b : ℝ} {f : ℝ → ℝ}

theorem normal_slope_le (s : EndSeq n) (m : ℕ) (x : ℝ) :
    |slope (s.r m) * x| ≤ |x| / s.d m := by
  have hd := s.d_pos m
  have ha : 1 / 2 ≤ √(s.p m) := by
    have h := end_p_pos s m
    nlinarith [sq_sqrt (show 0 ≤ s.p m by linarith), sqrt_nonneg (s.p m)]
  have hs : s.d m ≤ 2 * s.d m * √(s.p m) := by nlinarith
  obtain ⟨hr,hr',_⟩ := end_r_range s m
  rw [slope, end_sigma, abs_mul, abs_of_pos (div_pos hr (hd.trans_le hs)), div_mul_eq_mul_div]
  exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hr'.le)
    (hd.trans_le hs).le).trans (div_le_div_of_nonneg_left (abs_nonneg _) hd hs)

theorem phi_quad (x : ℝ) : |phi x - phi 0| ≤ |x| ^ 2 := by
  have h : 0 < k0 / 2 := by have := k0_pos; positivity
  simp only [phi, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    exp_zero, ← mul_sub, abs_mul, abs_of_pos h, sq_abs]
  rw [abs_of_nonpos (by linarith [(one_sub_exp_bounds x).1])]
  nlinarith only [(one_sub_exp_bounds x).1, (one_sub_exp_bounds x).2.1,
    mul_le_mul_of_nonneg_right k0_bounds.2 (one_sub_exp_bounds x).1, sq_nonneg x]

theorem linear_density (s : EndSeq n) (m : ℕ) (hf : LinearApprox (s.r m) f) :
    ∃ c : ℝ, ∀ x : ℝ, |f x * phi x - c*x| ≤ 2 * cubicC * (|x| / s.d m)^3 := by
  obtain ⟨c,hc,h⟩ := hf.cubic
  refine ⟨slope (s.r m) * c * phi 0, fun x => ?_⟩
  let u := slope (s.r m) * x
  let t := |x| / s.d m
  have hp := cubicC_pos
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (s.d_pos m).le
  have h1 : |u| ≤ t := normal_slope_le s m x
  have h2 : |x| ≤ t := by
    have hd : s.d m ≤ 1 := by nlinarith [s.r_pos m]
    exact le_div_self (abs_nonneg _) (s.d_pos m) hd
  have e : f x * phi x - slope (s.r m) * c * phi 0 * x =
      (f x - u*c) * phi x + u*c * (phi x - phi 0) := by unfold u; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul u]
  have h3 := (mul_le_of_le_one_right (abs_nonneg (f x - u*c)) (phi_bound x)).trans
    ((h x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 3) hp.le))
  have h4 := mul_le_mul (mul_le_mul h1 hc (abs_nonneg _) ht)
    ((phi_quad x).trans (pow_le_pow_left₀ (abs_nonneg _) h2 2)) (abs_nonneg _) (mul_nonneg ht hp.le)
  exact (add_le_add h3 h4).trans_eq (by change _ = 2*cubicC*t^3; ring)

theorem D_abs_int (j : ℕ) : Integrable (fun x => |D x| * |x| ^ j) := by
  obtain ⟨C,_,h⟩ := cut.res_weight j
  have hm : Measurable D := sign_meas.sub g_cont.measurable
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    ((hm.abs.mul (measurable_id.abs.pow_const j)).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : |D x| * (1 + |x| ^ j) * (1 + |x| ^ 2) ≤ C := h x
  rw [sq_abs] at he
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
    (by positivity)) he

theorem lin_D_int : Integrable (fun x => x * D x) := by
  have h := D_abs_int 1
  simp only [pow_one] at h
  exact h.mono' ((measurable_id.mul (sign_meas.sub g_cont.measurable)).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_eq_abs, abs_mul, mul_comm])

def errC := 2 * cubicC * ∫ x, |D x| * |x| ^ 3

theorem smooth_err (s : EndSeq n) (m : ℕ) (hf : LinearApprox (s.r m) f) :
    |Eg (fun x => (Real.sign x - gs (s.b m) x) * f x)| ≤
      errC * s.b m ^ 4 / s.d m ^ 3 := by
  let b := s.b m
  let d := s.d m
  have hb : 0 < b := s.b_pos m
  have hd : 0 < d := s.d_pos m
  have hp := cubicC_pos
  obtain ⟨c,hc⟩ := linear_density s m hf
  let A (x : ℝ) := D x * (f (b*x) * phi (b*x))
  let L (x : ℝ) := c*b * (x * D x)
  have hi : Integrable A := by
    have h : Continuous (fun x => f (b*x) * phi (b*x)) := by have := hf.cont; fun_prop
    exact D_int.mul_bdd (c := M) h.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (phi_bound _)).trans (hf.bound _))
  have hj : Integrable L := lin_D_int.const_mul _
  have he : (∫ x, L x) = 0 := by
    simp only [L, integral_const_mul, D, moment, mul_zero]
  have hscale : Eg (fun x => (Real.sign x - gs b x) * f x) = b * ∫ x, A x := by
    have h := gauss_affine (fun x => (Real.sign x - gs b x) * f x * phi x) hb 0
    simp only [add_zero, sign_smul hb, gs, mul_div_cancel_left₀ _ hb.ne', mul_assoc] at h
    rw [mul_comm b]
    simpa only [Eg, gs, A, D, mul_assoc] using! ((eq_div_iff hb.ne').mp h).symm
  change |Eg (fun x => (Real.sign x - gs b x) * f x)| ≤ errC * b^4 / d^3
  rw [hscale, abs_mul, abs_of_pos hb]
  have hh : |∫ x, A x| ≤ 2 * cubicC * (b/d)^3 * ∫ x, |D x| * |x|^3 := by
    rw [← sub_zero (∫ x, A x), ← he, ← integral_sub hi hj, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) ((D_abs_int 3).const_mul _) ?_)
    filter_upwards with x
    have hx : A x - L x = D x * (f (b*x) * phi (b*x) - c*(b*x)) := by unfold A L; ring
    rw [hx, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hc (b*x)) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_pos hb]
    change |D x| * (2 * cubicC * (b * |x| / d) ^ 3) = _
    ring
  exact (mul_le_mul_of_nonneg_left hh hb.le).trans_eq (by unfold errC; ring)
end
end Halfspace.Noise.Smoothing
