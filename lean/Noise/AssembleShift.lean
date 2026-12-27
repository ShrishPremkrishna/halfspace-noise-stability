import Noise.AssembleFirst

/-! Compare affine signs using the absolute-moment estimate on the two
sides of a threshold, including at atoms. -/
namespace Halfspace.Noise
open Real MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h C r : ℝ}

private lemma shift_support (a : Fin n → ℝ) (s d : ℝ) :
    Ex (fun x => |lin a x + s|) + d * Ex (fun x => Real.sign (lin a x + s)) ≤
    Ex (fun x => |lin a x + (s+d)|) := by
  rw [← Ex_mul_left, ← Ex_add]
  refine Ex_mono fun x => ?_
  rw [← add_assoc, ← sign_mul_abs' (lin a x + s), mul_comm d, ← mul_add]
  exact (le_abs_self _).trans (sign_prod_le _ _)

private lemma shift_one_side (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ h)
    (s d : ℝ) (he : d^2 = h^2) :
    d * (Ex (fun x => Real.sign (lin a x + s)) - Q1 s) ≤ 17 * h^2 := by
  have hv (y : ℝ) : |k0 * exp (-y^2 / 2)| ≤ 1 := by
    rw [abs_of_pos (mul_pos k0_pos (exp_pos _))]
    exact (mul_le_of_le_one_left (exp_pos _).le k0_bounds.2).trans
      (exp_le_one_iff.mpr (by linarith [sq_nonneg y]))
  have ht := (abs_le.mp (taylor1 zero_le_one Q_deriv Q1_deriv hv s d)).2
  rw [sq_abs, he] at ht
  linarith only [ht, shift_support a s d, (abs_le.mp (X.mean_error a ha s)).1,
    (abs_le.mp (X.mean_error a ha (s+d))).2, X.fourth_le a ha hd]

lemma affine_sign_mean (ha : ∑ i, a i ^ 2 = 1) (hh : 0 < h) (hd : ∀ i, |a i| ≤ h) (s : ℝ) :
    |Ex (fun x => Real.sign (lin a x - s)) - Eg (fun x => Real.sign (x - s))| ≤ 17*h := by
  rw [sign_mean, ← Q1_odd]
  simp only [sub_eq_add_neg]
  apply le_of_mul_le_mul_left _ hh
  rw [← abs_of_pos hh, ← abs_mul, abs_of_pos hh, abs_le]
  constructor <;> linarith only [shift_one_side ha hd (-s) h rfl, shift_one_side ha hd (-s) (-h) (neg_sq _)]

lemma Lip.signedAt {f : ℝ → ℝ} {L : ℝ} (hl : Lip f L) (s : ℝ) :
    Lip (fun x => Real.sign (x-s) * (f x - f s)) L := by
  intro x y
  dsimp only
  by_cases he : Real.sign (x-s) = Real.sign (y-s)
  · rw [he, ← mul_sub, sub_sub_sub_cancel_right]
    exact (sign_prod_le _ _).trans (hl _ _)
  have h : |x-s| + |y-s| = |x-y| := by
    rcases le_total x s with hx | hx
    · by_cases hy : s ≤ y
      · rw [abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hy),
          abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]; ring
      · have h' : s ≤ x := le_of_not_gt fun h' => he (by rw [Real.sign_of_neg (sub_neg.mpr h'),
            Real.sign_of_neg (sub_neg.mpr (lt_of_not_ge hy))])
        rw [le_antisymm hx h', sub_self, abs_zero, zero_add, abs_sub_comm]
    · by_cases hy : y ≤ s
      · rw [abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy),
          abs_of_nonneg (sub_nonneg.mpr (hy.trans hx))]; ring
      · have h' : x ≤ s := le_of_not_gt fun h' => he (by rw [Real.sign_of_pos (sub_pos.mpr h'),
            Real.sign_of_pos (sub_pos.mpr (lt_of_not_ge hy))])
        rw [le_antisymm h' hx, sub_self, abs_zero, zero_add, abs_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add ((sign_prod_le _ _).trans (hl x s))
    ((sign_prod_le _ _).trans (hl y s))).trans_eq ?_)
  rw [← mul_add, h]

private lemma Eg_shift_split (b : JetBound C r) (s : ℝ) :
    signCurve r s = Eg (fun y => Real.sign (y-s) * (H r s y - H r s s)) +
      H r s s * Eg (fun y => Real.sign (y-s)) := by
  have hC := b.pos
  have hr := b.lo
  have hi := ((b.lip s).signedAt s).gint (by positivity)
  have hs : GInt (fun y => Real.sign (y-s)) := by
    refine Integrable.mono' phi_int (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    rw [norm_eq_abs]
    exact (sign_prod_le _ _).trans_eq (abs_of_pos (phi_pos _))
  have e (y : ℝ) : Real.sign (y-s) * H r s y =
      Real.sign (y-s) * (H r s y - H r s s) + H r s s * Real.sign (y-s) := by ring
  simp only [signCurve, Eg, e, add_mul]
  rw [integral_add hi (hs.smul (H r s s))]
  simp only [mul_assoc, integral_const_mul]

lemma affine_cross (ha : ∑ i, a i ^ 2 = 1) (hh : 0 < h) (hd : ∀ i, |a i| ≤ h)
    (b : JetBound C r) (s : ℝ) :
    |Ex (fun x => Real.sign (lin a x - s) * H r s (lin a x)) - signCurve r s| ≤
      (30*C+17)*h := by
  have hC := b.pos
  have hr := b.lo
  have he := stein_comparison n a ha _ _ (by positivity) ((b.lip s).signedAt s)
  have hs : ∑ i, |a i|^3 ≤ h := (sum_abs_cube a ha).trans (sqrt_le_iff.mpr ⟨hh.le, X.fourth_le a ha hd⟩)
  have hm := mul_le_mul_of_nonneg_left (affine_sign_mean ha hh hd s) (abs_nonneg (H r s s))
  rw [← abs_mul] at hm
  have hsum := (abs_add_le _ _).trans (add_le_add he hm)
  rw [Eg_shift_split b]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hsum.trans ?_)
  · simp only [mul_sub, Ex_sub, Ex_mul_right]; ring
  · have hr' := b.hi
    have ht := H_bound r s s
    calc
      _ ≤ 30*(C*1)*h + 1*(17*h) := by gcongr
      _ = _ := by ring

end
end Halfspace.Noise
