import Noise.GaussJump
import Noise.GaussFourthNorm

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma Eg_abs_cube : Eg (fun x => |x| ^ 3) = 2 * k0 := by
  have hd (x : ℝ) : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h := gparts_tail (a := 0) (f := fun x => x ^ 2) (f' := fun x => 2 * x)
    (by fun_prop) (fun x _ => hd x) (phi_pow_int 2)
    (by simp only [GInt, mul_assoc]; exact phi_first_int.const_mul 2)
    (by simp only [GInt, ← pow_succ']; exact phi_pow_int 3)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero,
    show ∀ x : ℝ, x * x ^ 2 = x ^ 3 from fun x => by ring] at h
  have hh : (∫ x in Ioi (0 : ℝ), 2 * x * phi x) = 2 * phi 0 := by
    simp only [mul_assoc, integral_const_mul, phi_first_tail]
  have he := integral_comp_abs (f := fun x => x ^ 3 * phi x)
  simp only [phi_abs] at he
  rw [Eg, he, ← h, hh]
  simp [phi]
  ring

def scaledAbs (a : ℝ) (n : ℕ) (x : ℝ) := 2 * phi (a * x) * |x| ^ n * phi x

lemma scaledAbs_one (a : ℝ) :
    (∫ x, scaledAbs a 1 x) = 2 / π * (1 / (1 + a ^ 2)) := by
  simpa only [scaledAbs, pow_one, Eg] using phi_abs_scaled a

lemma scaledAbs_three (a : ℝ) :
    (∫ x, scaledAbs a 3 x) = 2 / π * (2 / (1 + a ^ 2) ^ 2) := by
  let d := √(1 + a ^ 2)
  have hp : 0 < d := by unfold d; positivity
  have hs : d ^ 2 = 1 + a ^ 2 := sq_sqrt (by positivity)
  have he (x : ℝ) : scaledAbs a 3 x = k0 / d ^ 3 * (|d * x| ^ 3 * phi (d * x)) := by
    have hh := phi_complete a 0 x
    simp only [add_zero, mul_zero, zero_div] at hh
    change phi (a * x) * phi x = phi 0 * phi (d * x) at hh
    rw [show phi 0 = k0 / 2 by simp [phi]] at hh
    rw [abs_mul, abs_of_pos hp]
    calc
      _ = 2 * |x| ^ 3 * (phi (a * x) * phi x) := by unfold scaledAbs; ring
      _ = _ := by rw [hh]; field_simp
  have hh := gauss_affine (fun y => |y| ^ 3 * phi y) hp 0
  simp only [add_zero] at hh
  simp only [he, integral_const_mul, hh]
  rw [show (∫ y : ℝ, |y| ^ 3 * phi y) = 2 * k0 from Eg_abs_cube, ← k0_sq, ← hs]
  ring

lemma scaledAbs_combine (a b c : ℝ) :
    (∫ x, b * scaledAbs a 1 x + c * scaledAbs a 3 x) =
      b * (2 / π * (1 / (1 + a ^ 2))) + c * (2 / π * (2 / (1 + a ^ 2) ^ 2)) := by
  have hi : Integrable (scaledAbs a 1) :=
    Integrable.of_integral_ne_zero (by rw [scaledAbs_one]; positivity)
  have hj : Integrable (scaledAbs a 3) :=
    Integrable.of_integral_ne_zero (by rw [scaledAbs_three]; positivity)
  rw [integral_add (hi.const_mul b) (hj.const_mul c), integral_const_mul, integral_const_mul,
    scaledAbs_one, scaledAbs_three]

lemma constA_eq (r : ℝ) :
    constA r = 2 / π * slope r ^ 5 * (3 + slope r ^ 2) / (1 + slope r ^ 2) ^ 2 := by
  let a := slope r
  have he (x : ℝ) : Real.sign x * iteratedDeriv 4 (H r 0) x * phi x =
      3 * a ^ 5 * scaledAbs a 1 x + (-a ^ 7) * scaledAbs a 3 x := by
    rw [H_iter r 0 3, gd_three, sub_zero, show r * x / √(1 - r ^ 2) = a * x by
      unfold a slope; ring]
    change Real.sign x * (2 * a ^ 4 * ((3 * (a * x) - (a * x) ^ 3) * phi (a * x))) * phi x = _
    unfold scaledAbs
    rcases lt_trichotomy x 0 with hx|hx|hx
    · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
    · simp [hx]
    · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
  simp only [constA, Eg, he, scaledAbs_combine]
  unfold a
  field_simp
  ring

lemma constD_eq (r : ℝ) :
    constD r = 2 / π * slope r ^ 3 * (slope r ^ 2 - 1) / (1 + slope r ^ 2) ^ 2 := by
  let a := slope r
  have he (x : ℝ) : |x| * iteratedDeriv 3 (H r 0) x * phi x =
      (-a ^ 3) * scaledAbs a 1 x + a ^ 5 * scaledAbs a 3 x := by
    rw [H_iter r 0 2, gd_two, sub_zero, show r * x / √(1 - r ^ 2) = a * x by
      unfold a slope; ring]
    change |x| * (2 * a ^ 3 * (((a * x) ^ 2 - 1) * phi (a * x))) * phi x = _
    unfold scaledAbs
    rw [show |x| ^ 3 = x ^ 2 * |x| by rw [pow_succ, sq_abs]]
    ring
  simp only [constD, Eg, he, scaledAbs_combine]
  unfold a
  field_simp
  ring

theorem gauss_coefficients : GaussCoefficients := by
  refine ⟨fun r _ _ => ⟨constA_eq r, constD_eq r, remH_fourth r⟩, ?_⟩
  intro t ht ht'
  exact norm_fourth (by nlinarith)

end
end Halfspace.Noise
