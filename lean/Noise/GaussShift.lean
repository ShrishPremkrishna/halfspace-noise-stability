import Noise.GaussNorm

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma shiftScale_eq {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    shiftScale r = (1 - r) / √(1 - r ^ 2) := by
  have h := sub_pos.2 hr'
  rw [shiftScale, sqrt_div h.le, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
    sqrt_mul h.le]
  have hd := sqrt_pos.2 h
  field_simp
  rw [sq_sqrt h.le]

lemma H_diag {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : ℝ) :
    H r s s = -Q1 (shiftScale r * s) := by
  rw [H, shiftScale_eq hr hr', ← Q1_odd]
  congr 1
  ring

lemma H_shift_deriv (t s x : ℝ) :
    HasDerivAt (fun y => H t y x) (-2 * gKernel t x s) s := by
  have he := ((hasDerivAt_id' s).const_sub (t * x)).div_const (√(1 - t ^ 2))
  refine ((Q1_deriv_phi _).comp s he).congr_deriv ?_
  rw [gKernel, show (s - t * x) / √(1 - t ^ 2) = -((t * x - s) / √(1 - t ^ 2)) by ring,
    phi_neg]
  ring

lemma normCurve_deriv {t : ℝ} (ht : t ^ 2 < 1) (s : ℝ) :
    HasDerivAt (normCurve t) (4 * phi s * Q1 (shiftScale (t ^ 2) * s)) s := by
  have hp := sqrt_pos.2 (sub_pos.2 ht)
  have h := Eg_deriv (F := fun z x => H t z x ^ 2)
    (D := fun z x => -4 * (H t z x * gKernel t x z)) (B := fun _ => 4 * (1 / √(1 - t ^ 2)))
    (fun _ => by fun_prop) (fun _ => by unfold gKernel; fun_prop)
    (fun z x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (H_bound _ _ _))
    (phi_int.const_mul _) (fun z x => by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_mul]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _)
        (H_bound _ _ _)).trans ?_) (by norm_num)
      rw [gKernel, abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (phi_bound _) hp.le)
    (fun z x => by
      refine ((H_shift_deriv t z x).pow 2).congr_deriv ?_
      norm_num
      ring) s
  refine h.congr_deriv ?_
  have he (x : ℝ) : -4 * (H t s x * gKernel t x s) * phi x =
      -4 * (H t s x * gKernel t s x) * phi s := by
    simp only [mul_assoc, gKernel_symm ht x s]
  simp only [Eg, he, integral_mul_const, integral_const_mul, gKernel_H ht,
    H_diag (sq_nonneg t) ht]
  ring

lemma signCurve_deriv {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (s : ℝ) :
    HasDerivAt (signCurve r) (4 * phi s * Q1 (shiftScale r * s)) s := by
  have h : √r ^ 2 < 1 := by rwa [sq_sqrt hr]
  have he := normCurve_deriv h s
  rw [show normCurve (√r) = signCurve (√r ^ 2) from funext (norm_eq_sign h), sq_sqrt hr] at he
  exact he

lemma signCurve_abs (r s : ℝ) : signCurve r |s| = signCurve r s := by
  rcases abs_choice s with he|he
  · rw [he]
  rw [he, signCurve, ← Eg_neg_arg, signCurve]
  have hh (x : ℝ) : H r (-s) (-x) = -H r s x := by
    rw [H, H, ← Q1_odd]
    congr 1
    ring
  simp only [hh, neg_sub_neg, show ∀ x : ℝ, s - x = -(x - s) from fun x => by ring,
    Real.sign_neg, neg_mul_neg]

lemma signCurve_strict {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    StrictMonoOn (signCurve r) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun x _ =>
    (signCurve_deriv hr hr' x).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx
  rw [(signCurve_deriv hr hr' x).deriv]
  have hp : 0 < shiftScale r := sqrt_pos.2 (div_pos (sub_pos.2 hr') (by positivity))
  exact mul_pos (mul_pos (by norm_num) (phi_pos _))
    (by simpa only [Q1_zero] using Q1_strictMono (mul_pos hp (show 0 < x from hx)))

lemma signCurve_surplus {r R s : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (hR' : R < 1) (hs : 0 ≤ s) :
    signCurve R s - G R ≤ signCurve r s - G r := by
  have hr' := lt_of_le_of_lt hR hR'
  have hR0 := hr.trans hR
  have hc : shiftScale R ≤ shiftScale r := by
    unfold shiftScale
    have h := sub_pos.2 hR'
    gcongr
  have hd (x : ℝ) := (signCurve_deriv hr hr' x).sub (signCurve_deriv hR0 hR' x)
  have hm : MonotoneOn (fun x => signCurve r x - signCurve R x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    change 0 ≤ deriv (signCurve r - signCurve R) x
    rw [(hd x).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (Q1_strictMono.monotone
      (mul_le_mul_of_nonneg_right hc (interior_subset hx))) (mul_pos (by norm_num) (phi_pos x)).le)
  have h := hm (self_mem_Ici) hs hs
  dsimp only at h
  rw [sign_arcsin r hr hr', sign_arcsin R hR0 hR'] at h
  linarith

theorem gauss_shift : GaussShift := by
  constructor
  · intro t ht ht' s
    have h : t ^ 2 < 1 := by nlinarith
    exact ⟨normCurve_deriv h s, signCurve_deriv (sq_nonneg _) h s, norm_eq_sign h s⟩
  intro R η hR hR' hη
  refine ⟨signCurve R η - G R, sub_pos.2 ?_, ?_⟩
  · rw [← sign_arcsin R hR.le hR']
    exact signCurve_strict hR.le hR' self_mem_Ici hη.le hη
  intro r s hr hr' hs
  have h := signCurve_surplus hr hr' hR' (abs_nonneg s)
  have hm := (signCurve_strict hR.le hR').monotoneOn hη.le (abs_nonneg s) hs
  rw [signCurve_abs r s] at h
  linarith

end
end Halfspace.Noise
