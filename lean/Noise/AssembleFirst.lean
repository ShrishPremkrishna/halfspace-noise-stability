import Noise.AssembleRegular
import Noise.AssembleNorm
import Noise.GaussShift

/-! Apply the corrected Stein comparison to the remainder, retaining the
linear term of the original sign exactly. -/
namespace Halfspace.Noise
open Real MeasureTheory
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h C r : ℝ}

def mainTerm (a : Fin n → ℝ) (r : ℝ) :=
  Ex (fun x => Real.sign (lin a x) * H r 0 (lin (direction a) x))

lemma JetBound.rem_mean (b : JetBound C r) (hr : r < 1) :
    Eg (remH r) = G r - (2/π) * slope r := by
  have hi := b.rem_test.lip.gint b.rem_test.hL
  have hq : GInt (fun x => k0 * slope r * |x|) := GInt.smul _ phi_abs_int
  have he (x : ℝ) : Real.sign x * H r 0 x = remH r x + k0 * slope r * |x| := by
    rw [remH, ← sign_mul_abs' x]; ring
  have hg := gauss_convolution.2 r b.lo hr
  simp only [signCurve, sub_zero, he, Eg, add_mul] at hg
  rw [integral_add hi hq] at hg
  have ha : (∫ x : ℝ, k0 * slope r * |x| * phi x) = k0 * slope r * k0 := by
    simp only [mul_assoc]
    rw [integral_const_mul, integral_const_mul, show (∫ x : ℝ, |x| * phi x) = k0 from Eg_abs]
  rw [ha] at hg
  unfold Eg
  rw [← k0_sq]
  linarith

lemma JetBound.rem_growth (b : JetBound C r) (x : ℝ) :
    |H r 0 x - k0 * slope r * x| ≤ (C * r^3) * |x|^3 := by
  have hc := b.pos
  have hr := b.lo
  have h0 (y : ℝ) : HasDerivAt (H r 0) (iteratedDeriv 1 (H r 0) y) y := by
    simpa only [iteratedDeriv_zero] using H_iter_deriv r 0 0 y
  have e := taylor2 (by positivity : 0 ≤ C*r^3) h0 (H_iter_deriv r 0 1)
    (H_iter_deriv r 0 2) (fun y => b.jet _ y 3 (by decide) (by decide)) 0 x
  simpa only [zero_add, H_zero, H_first_zero, show (1:ℕ)+1 = 2 from rfl, H_second_zero, mul_zero, add_zero,
    mul_comm x (k0 * slope r)] using e

lemma rem_replacement (p : RegularInput a h) (b : JetBound C r) :
    |mainTerm a r - k0 * slope r * √(W a) - Ex (fun x => remH r (lin (direction a) x))| ≤
      2 * (C*r^3) * (1000000000 * h * mass4 a) := by
  have hc := b.pos
  have hr := b.lo
  rw [mainTerm, ← Ex_direction a p.unit, ← Ex_mul_left, ← Ex_sub, ← Ex_sub]
  refine (abs_Ex_le _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left p.mean_third (by positivity))
  rw [← Ex_mul_left]
  apply Ex_mono
  intro x
  have e := different_sign_cost a (direction a) x (fun y => H r 0 y - k0*slope r*y)
    (by positivity : 0 ≤ C*r^3) b.rem_growth
  refine le_trans (le_of_eq (congrArg abs ?_)) e
  unfold remH; ring

lemma main_estimate (hc : GaussCoefficients) (p : RegularInput a h)
    (b : JetBound C r) (hr : r < 1) :
    |mainTerm a r - G r - k0 * slope r * (√(W a)-k0) +
      mass4 (direction a)/12 * (constA r - 2/π * slope r^3)| ≤
      10^20 * C * r * h * mass4 a := by
  have hh := p.pos
  have hC := b.pos
  have h0 := b.lo
  have hβ := mass4_nonneg a
  have he := stein_corrected n (direction a) (801*h) p.unit_u (by positivity) p.max_u _ _ _ b.rem_test
  rw [b.rem_mean hr, (hc.1 _ h0 hr).2.2] at he
  have he' := (abs_add_le _ _).trans (add_le_add (rem_replacement p b) he)
  have h1 : r^3 ≤ r := by simpa only [pow_one] using pow_le_pow_of_le_one h0 b.hi (show 1 ≤ 3 by decide)
  refine le_trans (le_of_eq (congrArg abs ?_)) (he'.trans ?_)
  · rw [← k0_sq]
    unfold mass4
    ring
  · have hu := mass4_nonneg (direction a)
    change 2 * (C*r^3) * _ + 10^5 * (C*r^3) * _ * mass4 (direction a) ≤ _
    have hB := p.B
    calc
      _ ≤ 2 * (C*r) * (1000000000*h*mass4 a) +
          10^5 * (C*r) * (801*h) * (100000000000 * mass4 a) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ C * r * h * mass4 a by positivity]

lemma square_estimate (hc : GaussCoefficients) (p : RegularInput a h) {t : ℝ}
    (b : JetBound C t) (ht : t < 1) :
    |Ex (fun x => H t 0 (lin (direction a) x)^2) - G (t^2) - mass4 (direction a) * normCoeff (t^2)| ≤
      10^20 * (6*C^2+2*C) * t^2 * h * mass4 a := by
  have hh := p.pos
  have hC := b.pos
  have h0 := b.lo
  have hβ := mass4_nonneg a
  have hu := mass4_nonneg (direction a)
  have ht' : t^3 ≤ t^2 := pow_le_pow_of_le_one h0 b.hi (by decide)
  have hB := p.B
  refine (norm_estimate gauss_norm hc b ht _ p.unit_u (by positivity) p.max_u).trans ?_
  calc
    _ ≤ 10^5 * ((6*C^2+2*C)*t^2) * (801*h) * (100000000000 * mass4 a) := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ (6*C^2+2*C)*t^2*h*mass4 a by positivity]

end
end Halfspace.Noise
