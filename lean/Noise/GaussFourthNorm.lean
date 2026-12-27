import Noise.GaussTranslate

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma fourth_of_product_deriv {N f g f₁ f₂ g₁ g₂ : ℝ → ℝ} {c a b : ℝ}
    (h : ∀ x, HasDerivAt N (c * (f x * g x)) x)
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (hf₂ : HasDerivAt f₂ a 0)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hg₂ : HasDerivAt g₂ b 0) :
    iteratedDeriv 4 N 0 = c * (a * g 0 + 3 * f₂ 0 * g₁ 0 + 3 * f₁ 0 * g₂ 0 + f 0 * b) := by
  have e1 : deriv N = fun x => c * (f x * g x) := funext fun x => (h x).deriv
  have e2 (x : ℝ) : HasDerivAt (deriv N) (c * (f₁ x * g x + f x * g₁ x)) x := by
    rw [e1]
    exact ((hf x).mul (hg x)).const_mul c
  have e3 (x : ℝ) : HasDerivAt (deriv (deriv N))
      (c * (f₂ x * g x + 2 * (f₁ x * g₁ x) + f x * g₂ x)) x := by
    rw [show deriv (deriv N) = fun y => c * (f₁ y * g y + f y * g₁ y) from
      funext fun y => (e2 y).deriv]
    refine ((((hf₁ x).mul (hg x)).add ((hf x).mul (hg₁ x))).const_mul c).congr_deriv ?_
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero, show deriv (deriv (deriv N)) =
      fun y => c * (f₂ y * g y + 2 * (f₁ y * g₁ y) + f y * g₂ y) from
        funext fun y => (e3 y).deriv]
  have hh := (((hf₂.mul (hg 0)).add (((hf₁ 0).mul (hg₁ 0)).const_mul 2)).add
    ((hf 0).mul hg₂)).const_mul c
  exact (hh.congr_deriv (by ring)).deriv

lemma gd_scaled_deriv (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => gd n (a * y)) (gd (n + 1) (a * x) * a) x := by
  simpa using! (gd_deriv n _).comp x ((hasDerivAt_id' x).const_mul a)

lemma norm_fourth_aux {t : ℝ} (ht : t ^ 2 < 1) (w : ℝ) :
    iteratedDeriv 4 (fun z => normCurve t (w * z)) 0 =
      -2 * (2 / π) * w ^ 4 * (shiftScale (t ^ 2) ^ 3 + 3 * shiftScale (t ^ 2)) := by
  let a := shiftScale (t ^ 2) * w
  have he (z : ℝ) : HasDerivAt (fun y => normCurve t (w * y))
      (4 * w * (gd 0 (w * z) * Q1 (a * z))) z := by
    refine ((normCurve_deriv ht _).comp z ((hasDerivAt_id' z).const_mul w)).congr_deriv ?_
    rw [gd_zero, show a * z = shiftScale (t ^ 2) * (w * z) from mul_assoc _ _ _]
    ring
  have hq (z : ℝ) : HasDerivAt (fun y => Q1 (a * y)) (2 * (gd 0 (a * z) * a)) z := by
    refine ((Q1_deriv_phi _).comp z ((hasDerivAt_id' z).const_mul a)).congr_deriv ?_
    rw [gd_zero]; ring
  have hh := fourth_of_product_deriv he (gd_scaled_deriv w 0)
    (fun z => (gd_scaled_deriv w 1 z).mul_const w) (((gd_scaled_deriv w 2 0).mul_const w).mul_const w)
    hq (fun z => ((gd_scaled_deriv a 0 z).mul_const a).const_mul 2)
    ((((gd_scaled_deriv a 1 0).mul_const a).mul_const a).const_mul 2)
  rw [hh, ← k0_sq]
  simp [gd_one, gd_two, Q1_zero, phi, a]
  ring

lemma norm_fourth {t : ℝ} (ht : t ^ 2 < 1) :
    fourth (fun x => H t 0 x ^ 2) =
      -2 * (2 / π) * t ^ 4 * (shiftScale (t ^ 2) ^ 3 + 3 * shiftScale (t ^ 2)) := by
  have h (x : ℝ) : HasDerivAt (fun y => H t 0 y ^ 2)
      (4 * slope t * H t 0 x * phi ((t * x - 0) / √(1 - t ^ 2))) x := by
    refine ((H_deriv t 0 x).pow 2).congr_deriv ?_
    norm_num
    ring
  have he := translateG_fourth h (by fun_prop)
    (B := 1) (fun x => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (H_bound _ _ _))
    (C := |4 * slope t|) (fun x => by
      rw [abs_mul, abs_mul (4 * slope t)]
      exact (mul_le_of_le_one_right (by positivity) (phi_bound _)).trans
        (mul_le_of_le_one_right (abs_nonneg _) (H_bound _ _ _)))
  have hh : (fun z => Eg (fun x => H t 0 (x + z) ^ 2)) = fun z => normCurve t (-t * z) := by
    have hh' (x z : ℝ) : H t 0 (x + z) = H t (-t * z) x := by
      unfold H
      rw [show t * (x + z) - 0 = t * x - -t * z by ring]
    simp only [hh', normCurve]
  rw [← he, hh, norm_fourth_aux ht]
  ring

end
end Halfspace.Noise
