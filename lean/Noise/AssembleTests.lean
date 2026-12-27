import Noise.ResampleBound
import Noise.SteinCorrected
import Noise.GaussKernel

/-! Smoothness at the sign change. Subtract the linear jet before multiplying by
the sign, so that two derivatives survive at zero. -/
namespace Halfspace.Noise
open Real Filter Topology
noncomputable section

structure JetBound (C v : ℝ) : Prop where
  pos : 0 < C
  lo : 0 ≤ v
  hi : v ≤ 1
  jet : ∀ (a x : ℝ) (j : ℕ), 1 ≤ j → j ≤ 7 → |iteratedDeriv j (H v a) x| ≤ C * v^j

variable {C v : ℝ}

lemma JetBound.first (h : JetBound C v) (a x : ℝ) :
    |iteratedDeriv 1 (H v a) x| ≤ C * v := by simpa only [pow_one] using h.jet a x 1 le_rfl (by decide)

lemma JetBound.lip (h : JetBound C v) (a : ℝ) : Lip (H v a) (C*v) := by
  intro x y
  exact local_mvt (H_iter_deriv v a 0) (fun z _ => h.first a z)

lemma H_negate (v x : ℝ) : H v 0 (-x) = -H v 0 x := by simp [H, neg_div]

lemma H_zero (v : ℝ) : H v 0 0 = 0 := by simp [H, Q1_zero]

lemma H_first_zero (v : ℝ) : iteratedDeriv 1 (H v 0) 0 = k0 * slope v := by
  rw [H_iter v 0 0]
  simp [phi]; ring

lemma H_second_zero (v : ℝ) : iteratedDeriv 2 (H v 0) 0 = 0 := by
  rw [H_iter v 0 1, gd_one]; simp

lemma H_third_zero (v : ℝ) : iteratedDeriv 3 (H v 0) 0 = -k0 * slope v ^ 3 := by
  rw [H_iter v 0 2, gd_two]
  simp [phi]; ring

lemma H_fourth_zero (v : ℝ) : iteratedDeriv 4 (H v 0) 0 = 0 := by
  rw [H_iter v 0 3, gd_three]; simp

lemma sign_prod_le (x y : ℝ) : |Real.sign x * y| ≤ |y| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound x)

lemma signed_deriv_ne {f : ℝ → ℝ} {d x : ℝ} (hx : x ≠ 0) (h : HasDerivAt f d x) :
    HasDerivAt (fun y => Real.sign y * f y) (Real.sign x * d) x := by
  refine (h.const_mul (Real.sign x)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hx with hn | hp
  · filter_upwards [gt_mem_nhds hn] with y hy
    rw [Real.sign_of_neg hy, Real.sign_of_neg hn]
  · filter_upwards [lt_mem_nhds hp] with y hy
    rw [Real.sign_of_pos hy, Real.sign_of_pos hp]

lemma signed_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : f 0 = 0) (hg : g 0 = 0) (x : ℝ) :
    HasDerivAt (fun y => Real.sign y * f y) (Real.sign x * g x) x := by
  by_cases hx : x = 0
  · subst x
    have h := (hd 0).tendsto_slope_zero
    rw [hg] at h ⊢
    rw [mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    refine squeeze_zero_norm (a := fun t : ℝ => ‖t⁻¹ • (f (0+t) - f 0)‖) (fun t => ?_)
      (by simpa only [norm_zero] using h.norm)
    simp only [hf, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (sign_prod_le _ _) (abs_nonneg _)
  · exact signed_deriv_ne hx (hd x)

lemma signed_cont {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ x, DifferentiableAt ℝ f x) : Continuous (fun y => Real.sign y * f y) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have ht := (hc.tendsto 0).norm
    rw [h0, norm_zero] at ht
    rw [ContinuousAt, h0, mul_zero]
    exact squeeze_zero_norm (fun y => by simpa only [norm_eq_abs] using sign_prod_le y (f y)) ht
  · exact (signed_deriv_ne hx (hd x).hasDerivAt).continuousAt

lemma rem_first (v x : ℝ) : HasDerivAt (remH v)
    (Real.sign x * (iteratedDeriv 1 (H v 0) x - k0 * slope v)) x := by
  apply signed_deriv (f := fun y => H v 0 y - k0 * slope v * y)
    (g := fun y => iteratedDeriv 1 (H v 0) y - k0 * slope v)
  · intro y
    simpa only [iteratedDeriv_zero, mul_one] using!
      (H_iter_deriv v 0 0 y).sub ((hasDerivAt_id' y).const_mul (k0 * slope v))
  · simp [H_zero]
  · simp [H_first_zero]

lemma rem_second (v x : ℝ) : HasDerivAt (deriv (remH v))
    (Real.sign x * iteratedDeriv 2 (H v 0) x) x := by
  rw [show deriv (remH v) = _ from funext fun y => (rem_first v y).deriv]
  exact signed_deriv (fun y => (H_iter_deriv v 0 1 y).sub_const (k0*slope v))
    (by rw [H_first_zero, sub_self]) (H_second_zero v) x

lemma JetBound.rem_test (h : JetBound C v) : SteinTest (remH v) (2 * (C*v)) (C*v^3) := by
  have hd : Differentiable ℝ (remH v) := fun x => (rem_first v x).differentiableAt
  have he : d2 (remH v) = fun x => Real.sign x * iteratedDeriv 2 (H v 0) x :=
    funext fun x => (rem_second v x).deriv
  have hC := h.pos
  have hv := h.lo
  refine ⟨by positivity, by positivity, Lip.of_deriv hd ?_, ?_, hd,
    fun x => (rem_second v x).differentiableAt, ?_, ?_⟩
  · intro x
    rw [(rem_first v x).deriv, ← H_first_zero]
    exact (sign_prod_le _ _).trans ((abs_sub _ _).trans (by linarith [h.first 0 x, h.first 0 0]))
  · intro x
    rw [remH, remH, H_negate, Real.sign_neg]; ring
  · rw [he]
    have hd' (x) := (H_iter_deriv v 0 2 x).differentiableAt
    exact signed_cont (continuous_iff_continuousAt.mpr fun x => (hd' x).continuousAt)
      (H_second_zero v) hd'
  · intro x hx
    rw [d3, he]
    have ht := signed_deriv_ne hx (H_iter_deriv v 0 2 x)
    rw [ht.deriv]
    exact ⟨ht.differentiableAt, (sign_prod_le _ _).trans (h.jet _ _ 3 (by decide) (by decide))⟩

def signedFourth (r x : ℝ) := Real.sign x * iteratedDeriv 4 (H r 0) x
def signedThird (r x : ℝ) :=
  Real.sign x * (iteratedDeriv 3 (H r 0) x - iteratedDeriv 3 (H r 0) 0)

lemma signedThird_deriv (v x : ℝ) : HasDerivAt (signedThird v) (signedFourth v x) x :=
  signed_deriv (fun y => (H_iter_deriv v 0 3 y).sub_const (iteratedDeriv 3 (H v 0) 0))
    (sub_self _) (H_fourth_zero v) x

lemma JetBound.signedFourth_lip (h : JetBound C v) : Lip (signedFourth v) (C*v^5) := by
  have hd (x) := (H_iter_deriv v 0 4 x).differentiableAt
  apply Lip.off_zero (signed_cont (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
    (H_fourth_zero v) hd)
  intro x hx
  have ht := signed_deriv_ne hx (H_iter_deriv v 0 4 x)
  refine ⟨ht.differentiableAt, ?_⟩
  rw [ht.deriv]
  exact (sign_prod_le _ _).trans (h.jet _ _ 5 (by decide) (by decide))

end
end Halfspace.Noise
