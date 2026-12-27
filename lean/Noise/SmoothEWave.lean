import Noise.SmoothEBand

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology Finset
noncomputable section
attribute [local fun_prop] g_cont k_cont

variable {a b : ℝ}

def wave (b a t y : ℝ) (j : ℕ) (f : ℝ → ℝ) :=
  ∫ x, g (y + 2 * (a*x) / b) * gd j x * f (t * (b*y+a*x))

def peak (b a t y : ℝ) (j : ℕ) (f : ℝ → ℝ) :=
  ∫ z, k z * gd j (b * (z-y) / (2*a)) * f (t*b*((z+y)/2))

theorem peak_change (hb : 0 < b) (ha : 0 < a) (t y : ℝ) (j : ℕ) (f : ℝ → ℝ) :
    (∫ x, 2 * k (y + 2*(a*x)/b) * (2*a/b) * gd j x * f (t*(b*y+a*x))) =
      2 * peak b a t y j f := by
  let G (z : ℝ) := k z * gd j (b * (z-y) / (2*a)) * f (t*b*((z+y)/2))
  have e (x : ℝ) : 2 * k (y + 2*(a*x)/b) * (2*a/b) * gd j x * f (t*(b*y+a*x)) =
      2 * (2*a/b) * G (2*a/b * x + y) := by
    dsimp only [G]
    rw [show b*(2*a/b*x+y-y)/(2*a)=x by field_simp; ring,
      show t*b*((2*a/b*x+y+y)/2) = t*(b*y+a*x) by field_simp; ring,
      show y + 2*(a*x)/b = 2*a/b*x+y by ring]
    ring
  simp only [e, integral_const_mul, gauss_affine G (show 0 < 2*a/b by positivity)]
  change _ = 2 * ∫ z, G z
  field_simp

lemma k_unif : ∃ C : ℝ, ∀ x, |k x| ≤ C := by
  obtain ⟨C, _, h⟩ := k_tail 0
  exact ⟨C, fun x => by have := h x; rw [pow_zero] at this; linarith [abs_nonneg (k x)]⟩

theorem wave_parts (hb : 0 < b) (ha : 0 < a) (t y : ℝ) (j : ℕ) (f f' : ℝ → ℝ)
    (hd : ∀ u, HasDerivAt f (f' u) u) (hc : Continuous f')
    (hf : ∀ u, |f u| ≤ 1) (hf' : ∀ u, |f' u| ≤ 1) :
    t*a * wave b a t y j f' = -(2 * peak b a t y j f + wave b a t y (j+1) f) := by
  let P (x : ℝ) := y + 2*(a*x)/b
  let L (x : ℝ) := t*(b*y+a*x)
  have hcf := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have hP : Continuous P := by unfold P; fun_prop
  have hL : Continuous L := by unfold L; fun_prop
  have hi (i : ℕ) : Integrable (fun x => g (P x) * gd i x) :=
    int_mul_gd (g_cont.comp hP) (fun x => g_bound _) i
  have h₁ (i : ℕ) : Integrable (fun x => g (P x) * gd i x * f (L x)) :=
    (hi i).mul_bdd (hcf.comp hL).aestronglyMeasurable (Eventually.of_forall fun x => hf _)
  have h₂ : Integrable (fun x => g (P x) * gd j x * f' (L x)) :=
    (hi j).mul_bdd (hc.comp hL).aestronglyMeasurable (Eventually.of_forall fun x => hf' _)
  have h₃ : Integrable (fun x => 2 * k (P x) * (2*a/b) * gd j x * f (L x)) := by
    obtain ⟨C,hC⟩ := k_unif
    have hh : Integrable (fun x => 2 * k (P x) * (2*a/b) * gd j x) := by
      refine int_mul_gd (B := 2 * C * (2*a/b)) (by fun_prop) (fun x => ?_) _
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (show 0 < 2*a/b by positivity)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) zero_le_two) (by positivity)
    exact hh.mul_bdd (hcf.comp hL).aestronglyMeasurable (Eventually.of_forall fun x => hf _)
  have hdP (x : ℝ) : HasDerivAt P (2*a/b) x := by
    refine (((((hasDerivAt_id' x).const_mul a).const_mul 2).div_const b).const_add y).congr_deriv ?_
    ring
  have hdL (x : ℝ) : HasDerivAt L (t*a) x := by
    refine ((((hasDerivAt_id' x).const_mul a).const_add (b*y)).const_mul t).congr_deriv ?_
    ring
  have hu (x : ℝ) : HasDerivAt (fun x => g (P x) * gd j x)
      (2 * k (P x) * (2*a/b) * gd j x + g (P x) * gd (j+1) x) x :=
    ((g_deriv _).comp x (hdP x)).mul (gd_deriv _ _)
  have hv (x : ℝ) : HasDerivAt (fun x => f (L x)) (t*a * f' (L x)) x :=
    ((hd _).comp x (hdL x)).congr_deriv (mul_comm _ _)
  have h₄ : Integrable (fun x => g (P x) * gd j x * (t*a*f' (L x))) := by
    simp only [mul_left_comm (g _ * gd _ _) (t*a)]
    exact h₂.const_mul _
  have h₅ : Integrable (fun x =>
      (2 * k (P x) * (2*a/b) * gd j x + g (P x) * gd (j+1) x) * f (L x)) := by
    simp only [add_mul]
    exact h₃.add (h₁ _)
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun x => g (P x) * gd j x)
    (u' := fun x => 2 * k (P x) * (2*a/b) * gd j x + g (P x) * gd (j+1) x)
    (v := fun x => f (L x)) (v' := fun x => t*a*f' (L x))
    (fun x _ => hu x) (fun x _ => hv x)
    h₄ h₅ (h₁ _)
  simp only [mul_left_comm (g _ * gd _ _) (t*a), integral_const_mul, add_mul,
    integral_add h₃ (h₁ _)] at he
  rw [← peak_change hb ha]
  exact he
end
end Halfspace.Noise.Smoothing
