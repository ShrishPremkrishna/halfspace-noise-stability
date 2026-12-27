import Noise.SteinThird

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

variable {f g q : ℝ → ℝ} {L M : ℝ}

lemma GInt.add (hf : GInt f) (hg : GInt g) : GInt (fun x => f x + g x) := by
  simp only [GInt, add_mul]
  exact Integrable.add hf hg

lemma GInt.sub (hf : GInt f) (hg : GInt g) : GInt (fun x => f x - g x) := by
  simp only [GInt, sub_mul]
  exact Integrable.sub hf hg

lemma GInt.smul (c : ℝ) (hf : GInt f) : GInt (fun x => c * f x) := by
  simp only [GInt, mul_assoc]
  exact Integrable.const_mul hf c

lemma GInt.pow_bound {B : ℝ} (hc : Continuous f) (hb : ∀ x, |f x| ≤ B) (n : ℕ) :
    GInt (fun x => x ^ n * f x) := by
  refine Integrable.mono' ((phi_pow_int n).abs.const_mul B)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  simp only [norm_eq_abs, abs_mul]
  calc
    _ = |f x| * (|x ^ n| * |phi x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb x) (by positivity)

lemma Lip.pow_int (hf : Lip f L) (hL : 0 ≤ L) (n : ℕ) : GInt (fun x => x ^ n * f x) := by
  have hc := (hf.withBound hL).continuous
  refine Integrable.mono' ((((phi_pow_int (n + 1)).abs).const_mul L).add
    ((phi_pow_int n).abs.const_mul |f 0|)) (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  have ha := hf x 0
  rw [sub_zero] at ha
  have hb : |f x| ≤ L * |x| + |f 0| := by linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  simp only [norm_eq_abs, Pi.add_apply, pow_succ, abs_mul]
  calc
    _ ≤ |x ^ n| * (L * |x| + |f 0|) * |phi x| := by gcongr
    _ = _ := by ring

lemma Lip.he4_int (hf : Lip f L) (hL : 0 ≤ L) : GInt (fun x => He4 x * f x) := by
  simpa only [He4, add_mul, sub_mul, mul_assoc] using!
    ((hf.pow_int hL 4).sub ((hf.pow_int hL 2).smul 6)).add ((hf.gint hL).smul 3)

/-- Combining the three integrations by parts before taking the integral leaves a single
total derivative. Its primitive and derivative are both absolutely integrable. -/
def hermitePrim (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (x ^ 4 - 2 * x ^ 2 - 1) * stein q x + 4 * (x * deriv (stein q) x) +
    4 * d2 (stein q) x - (x ^ 3 - 3 * x) * Eg q

namespace SteinTest
variable (h : SteinTest q L M)
include h

lemma prim_int : GInt (hermitePrim q) := by
  have hL := h.hL
  have hp := GInt.pow_bound h.sol_diff.continuous (h.lip.stein_bound hL)
  have hi := (hp 4).sub ((hp 2).smul 2) |>.sub (GInt.of_bound h.sol_diff.continuous
    (h.lip.stein_bound hL))
  have hj := (h.lip.stein_lip hL).pow_int (by positivity) 1
  have hk := GInt.of_bound h.sol_diff''.continuous h.curvature
  have hc := GInt.pow_bound (f := fun _ => Eg q) continuous_const (fun _ => le_refl |Eg q|)
  unfold hermitePrim
  simpa only [pow_one, sub_mul, mul_assoc, one_mul] using!
    ((hi.add (hj.smul 4)).add (hk.smul 4)).sub ((hc 3).sub ((hc 1).smul 3))

lemma prim_deriv (x : ℝ) : HasDerivAt (fun y => hermitePrim q y * phi y)
    (He4 x * q x * phi x + 4 * (d3 (stein q) x * phi x)) x := by
  have h1 := (((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul 2)).sub_const 1).mul
    (h.sol_diff x).hasDerivAt
  have h2 := ((hasDerivAt_id' x).mul (h.sol_diff' x).hasDerivAt).const_mul 4
  have h3 := (h.sol_diff'' x).hasDerivAt.const_mul 4
  have h4 := ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 3)).mul_const (Eg q)
  refine ((((h1.add h2).add h3).sub h4).mul (phi_deriv x)).congr_deriv ?_
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, He4, d3, d2,
    (h.lip.stein_deriv h.hL x).deriv]
  ring

lemma hermite : fourth q = -4 * Eg (d3 (stein q)) := by
  have hM := h.hM
  have hi := h.lip.he4_int h.hL
  have hj := h.third_lip.gint (by positivity)
  unfold GInt at hi hj
  have he := integral_eq_zero_of_hasDerivAt_of_integrable h.prim_deriv
    (hi.add (hj.const_mul 4)) h.prim_int
  rw [integral_add hi (hj.const_mul 4), integral_const_mul] at he
  unfold fourth Eg
  linarith

end SteinTest

theorem stein_hermite : SteinHermite := fun _ _ _ h => ⟨h.third_lip, h.hermite⟩

end
end Halfspace.Noise
