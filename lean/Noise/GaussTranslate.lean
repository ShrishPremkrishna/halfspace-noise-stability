import Noise.GaussShift

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

@[fun_prop] lemma gd_cont (n : ℕ) : Continuous (gd n) :=
  continuous_iff_continuousAt.2 fun x => (gd_deriv n x).continuousAt

lemma int_mul_gd {f : ℝ → ℝ} {B : ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ B) (n : ℕ) :
    Integrable (fun x => f x * gd n x) := by
  refine Integrable.mono' ((gd_int n).abs.const_mul B)
    (hc.mul (gd_cont n)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hb _) (abs_nonneg _)

/-- Move the derivative onto the Gaussian by parts. The dominant for the
differentiation step only needs a bound for the first derivative of the test. -/
def translateG (f : ℝ → ℝ) (n : ℕ) (z : ℝ) := ∫ x : ℝ, f (x + z) * gd n x

lemma translateG_deriv {f g : ℝ → ℝ} {B C : ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) (hb : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ C)
    (n : ℕ) (z : ℝ) : HasDerivAt (translateG f n) (-translateG f (n + 1) z) z := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hi (n : ℕ) : Integrable (fun x => f (x + z) * gd n x) :=
    int_mul_gd (f := fun x => f (x + z)) (by fun_prop) (fun x => hb _) n
  have hi' : Integrable (fun x => g (x + z) * gd n x) :=
    int_mul_gd (f := fun x => g (x + z)) (by fun_prop) (fun x => hg _) n
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => f (x + z)) (u' := fun x => g (x + z)) (v := gd n) (v' := gd (n+1))
    (fun x _ => by simpa using! (hd _).comp x ((hasDerivAt_id' x).add_const z))
    (fun x _ => gd_deriv n x) (hi _) hi' (hi _)
  unfold translateG
  rw [he, neg_neg]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := univ) (F := fun b x => f (x + b) * gd n x)
    (F' := fun b x => g (x + b) * gd n x)
    (bound := fun x => C * |gd n x|) univ_mem
    (Eventually.of_forall fun b => Continuous.aestronglyMeasurable (by fun_prop))
    (hi n) hi'.aestronglyMeasurable ?_ ((gd_int n).abs.const_mul C) ?_).2
  · filter_upwards with x b _
    rw [norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hg _) (abs_nonneg _)
  · filter_upwards with x b _
    simpa using! ((hd _).comp b ((hasDerivAt_id' b).const_add x)).mul_const (gd n x)

lemma translateG_fourth {f g : ℝ → ℝ} {B C : ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) (hb : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ C) :
    iteratedDeriv 4 (fun z => Eg (fun x => f (x + z))) 0 = fourth f := by
  have he (n : ℕ) : deriv (translateG f n) = fun z => -translateG f (n + 1) z :=
    funext fun z => (translateG_deriv hd hc hb hg n z).deriv
  have hh : (fun z => Eg (fun x => f (x + z))) = translateG f 0 := by
    funext z
    simp only [translateG, Eg, gd_zero]
  rw [hh]
  have recu (n : ℕ) : deriv (deriv (translateG f n)) = translateG f (n + 2) := by
    rw [he]
    funext z
    exact (translateG_deriv hd hc hb hg (n+1) z).neg.deriv.trans (neg_neg _)
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, recu, recu]
  change translateG f 4 0 = fourth f
  simp only [translateG, gd_four, add_zero, fourth, Eg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  ring

end
end Halfspace.Noise
