import Noise.AssembleCross
import Noise.GaussCoefficients

/-! Cancellation of the term proportional to the fourth mass. -/
namespace Halfspace.Noise
open Real
noncomputable section

def cThird (r : ℝ) := (1-r)/(3*r)
def cFourth (r : ℝ) := (1-r)*(1-3*r)/(12*r^2)

private lemma cancel_aux (r q K : ℝ) (_hr : 0 < r) (hq : 0 < q) (hs : q^2 = 1-r^2) :
    let A := K * (r/q)^5 * (3+(r/q)^2) / (1+(r/q)^2)^2
    let D := K * (r/q)^3 * ((r/q)^2-1) / (1+(r/q)^2)^2
    (A-K*(r/q)^3)/6 + 2*cThird r*D + 2*cFourth r*A +
      K*r^2*(( (1-r)/q )^3 + 3*((1-r)/q))/6 = 0 := by
  have h1 : 1 + (r/q)^2 = 1/q^2 := by rw [div_pow]; field_simp; linarith
  dsimp only
  rw [h1, cThird, cFourth]
  field_simp
  ring_nf
  rw [show q^4 = (1-r^2)^2 by rw [← hs]; ring, hs]
  ring

theorem cancel_fourth {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (constA r - 2/π * slope r^3)/6 + 2*cThird r*constD r +
      2*cFourth r*constA r + normCoeff r = 0 := by
  have hp : 0 < 1 - r^2 := by nlinarith
  rw [normCoeff, shiftScale_eq hr.le hr', constA_eq, constD_eq]
  exact cancel_aux r _ _ hr (sqrt_pos.mpr hp) (sq_sqrt hp.le)

lemma scale_third {r u v e : ℝ} (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e)
    (h : |u-v| ≤ e * r^3) : |cThird r * u - cThird r * v| ≤ e * r := by
  have hc : |cThird r| ≤ 1/r := by
    rw [cThird, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hr'.le) (by positivity))]
    field_simp
    linarith
  rw [← mul_sub, abs_mul]
  calc
    _ ≤ (1/r)*(e*r^3) := mul_le_mul hc h (abs_nonneg _) (by positivity)
    _ = e*r^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) he

lemma scale_fourth {r u v e B : ℝ} (hr : 0 < r) (hr' : r < 1) (he : 0 ≤ e) (hB : 0 ≤ B)
    (h : |u-v| ≤ e * r^4) : |cFourth r * B * u - cFourth r * B * v| ≤ e * r * B := by
  have hc : |cFourth r| ≤ 1/r^2 := by
    rw [cFourth, abs_div, abs_mul, abs_of_pos (sub_pos.mpr hr'),
      abs_of_pos (by positivity : 0 < 12*r^2)]
    have h3 : |1-3*r| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    field_simp
    rw [mul_comm r 3]
    nlinarith [abs_nonneg (1-3*r)]
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hB]
  calc
    _ ≤ (1/r^2)*B*(e*r^4) := by gcongr
    _ = e*r^2*B := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) he) hB

end
end Halfspace.Noise
