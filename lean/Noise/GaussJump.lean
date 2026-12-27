import Noise.GaussTranslate

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma sign_integrable {f : ℝ → ℝ} (hi : Integrable f) :
    Integrable (fun x => Real.sign x * f x) := by
  refine Integrable.mono' hi.abs (sign_meas.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (sign_bound _)

/-- Splitting at zero gives one boundary value from each side, of the same sign. -/
lemma sign_integral_deriv {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : Integrable f) (hg : Integrable g) :
    (∫ x : ℝ, Real.sign x * g x) = -2 * f 0 := by
  have hm := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun y _ => hd y) hg.integrableOn hf.integrableOn
  have hp := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun y _ => hd y) hg.integrableOn hf.integrableOn
  have h1 := integral_Iic_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hd y) hg.integrableOn hm
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => hd y) hg.integrableOn hp
  have hi := sign_integrable hg
  have he : (∫ x in Iic (0 : ℝ), Real.sign x * g x) = -(∫ x in Iic (0 : ℝ), g x) := by
    rw [← integral_neg, integral_Iic_eq_integral_Iio, integral_Iic_eq_integral_Iio]
    exact setIntegral_congr_fun measurableSet_Iio fun x (hx : x < 0) => by
      rw [Real.sign_of_neg hx, neg_one_mul]
  have he' : (∫ x in Ioi (0 : ℝ), Real.sign x * g x) = (∫ x in Ioi (0 : ℝ), g x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by
      rw [Real.sign_of_pos hx, one_mul]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hi.integrableOn hi.integrableOn,
    he, he', h1, h2]
  ring

def signedG (f : ℝ → ℝ) (n : ℕ) := ∫ x : ℝ, Real.sign x * (f x * gd n x)

lemma signedG_step {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hf : ∀ n, Integrable (fun x => f x * gd n x))
    (hg : ∀ n, Integrable (fun x => g x * gd n x)) (n : ℕ) :
    signedG f (n + 1) = -signedG g n - 2 * (f 0 * gd n 0) := by
  have he := sign_integral_deriv (f := fun x => f x * gd n x)
    (g := fun x => g x * gd n x + f x * gd (n + 1) x)
    (fun x => (hd x).mul (gd_deriv n x)) (hf n) ((hg n).add (hf _))
  simp only [mul_add] at he
  rw [integral_add (sign_integrable (hg _)) (sign_integrable (hf _))] at he
  unfold signedG
  linarith

lemma int_lin_gd (n : ℕ) : Integrable (fun x => x * gd n x) := by
  unfold gd
  induction gp n using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul, mul_add]
    exact hp.add hq
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    have he (x : ℝ) : x * (a * x ^ k * phi x) = a * (x ^ (k + 1) * phi x) := by ring
    simp only [he]
    exact (phi_pow_int (k + 1)).const_mul a

lemma H_iter_int (r s : ℝ) (j n : ℕ) :
    Integrable (fun x => iteratedDeriv j (H r s) x * gd n x) := by
  have hc : Continuous (iteratedDeriv j (H r s)) :=
    continuous_iff_continuousAt.2 fun x => (H_iter_deriv _ _ _ _).continuousAt
  cases j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact int_mul_gd (H_cont _ _) (H_bound _ _) _
  | succ j =>
    refine int_mul_gd hc (B := |2 * slope r ^ (j + 1)| * ∫ y : ℝ, |gd (j + 1) y|) ?_ _
    intro x
    rw [H_iter, abs_mul]
    exact mul_le_mul_of_nonneg_left (gd_bound _ _) (abs_nonneg _)

lemma remH_fourth (r : ℝ) :
    fourth (remH r) = constA r - 2 / π * slope r ^ 3 := by
  let c := k0 * slope r
  let f := fun x => H r 0 x - c * x
  let g := fun x => iteratedDeriv 1 (H r 0) x - c
  have hf (n : ℕ) : Integrable (fun x => f x * gd n x) := by
    simp only [f, sub_mul, mul_assoc]
    exact (int_mul_gd (H_cont r 0) (H_bound _ _) n).sub ((int_lin_gd n).const_mul c)
  have hg (n : ℕ) : Integrable (fun x => g x * gd n x) := by
    simp only [g, sub_mul]
    exact (H_iter_int r 0 1 n).sub ((gd_int n).const_mul c)
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    have h := H_iter_deriv r 0 0 x
    rw [iteratedDeriv_zero] at h
    exact (h.sub ((hasDerivAt_id' x).const_mul c)).congr_deriv (by unfold g; rw [mul_one])
  have hd' (x : ℝ) : HasDerivAt g (iteratedDeriv 2 (H r 0) x) x :=
    (H_iter_deriv r 0 1 x).sub_const c
  have e : fourth (remH r) = signedG f 4 := by
    simp only [fourth, remH, Eg, signedG, gd_four, f, c]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    ring
  have e' : signedG (iteratedDeriv 4 (H r 0)) 0 = constA r := by
    simp only [signedG, constA, gd_zero, Eg, mul_assoc]
  rw [e, signedG_step hd hf hg 3, signedG_step hd' hg (H_iter_int r 0 2) 2,
    signedG_step (H_iter_deriv r 0 2) (H_iter_int r 0 2) (H_iter_int r 0 3) 1,
    signedG_step (H_iter_deriv r 0 3) (H_iter_int r 0 3) (H_iter_int r 0 4) 0, e']
  unfold f g c
  rw [H_iter r 0 0, H_iter r 0 1, H_iter r 0 2, ← k0_sq]
  simp [gd_three, gd_two, gd_one, H, Q1_zero, phi]
  ring

end
end Halfspace.Noise
