import Noise.RoundDecay

/-! Periodization of the two kernels with compact spectrum at the endpoint scale. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory
open scoped FourierTransform
noncomputable section

lemma frequency_scale (f : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (n : ℤ) :
    𝓕 (fun x : ℝ => (f (a*x) : ℂ)) n =
      a⁻¹ • (∫ x : ℝ, (f x : ℂ) * Complex.exp (-((2 * π * n / a) * x : ℝ) * Complex.I)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← abs_of_pos (inv_pos.mpr ha),
    ← Measure.integral_comp_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm, show -2 * π * x * (n : ℝ) = -(2 * π * n / a * (a*x)) by field_simp,
    Complex.ofReal_neg]

lemma poisson {f : ℝ → ℝ} (hf : Decay f) (hc : Continuous f)
    (hs : ∀ t : ℝ, 1 / 100 < |t| →
      (∫ x : ℝ, (f x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) (y : ℝ) :
    HasSum (fun l : ℤ => 2 * r * f (r * (y + 2 * l))) (∫ x, f x) := by
  have ha : 0 < 2 * r := by positivity
  let g := fun x : ℝ => (f (2 * r * x) : ℂ)
  have off (n : ℤ) (hn : n ≠ 0) : 𝓕 g n = 0 := by
    unfold g
    rw [frequency_scale f ha n, hs _, smul_zero]
    rw [abs_div, abs_of_pos ha, lt_div_iff₀ ha, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [pi_gt_three]
  have hsum : Summable (fun n : ℤ => 𝓕 g n) := (hasSum_single 0 off).summable
  have hg : Continuous g := by unfold g; fun_prop
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hg one_lt_two
    (hf.scale ha).big hsum (y / 2)
  conv_rhs at h => rw [tsum_eq_single (0 : ℤ) (fun n hn => by rw [off n hn, zero_mul])]
  simp only [AddCircle.fourier_zero, mul_one] at h
  have hz : 𝓕 g ((0 : ℤ) : ℝ) = (2 * r)⁻¹ • (↑(∫ x, f x) : ℂ) := by
    unfold g
    rw [frequency_scale f ha]
    simp [integral_complex_ofReal]
  rw [hz] at h
  have h' : (∑' l : ℤ, f (r * (y + 2 * l))) = (2 * r)⁻¹ * ∫ x, f x := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, Complex.ofReal_mul, ← Complex.real_smul, ← h]
    refine tsum_congr fun l => ?_
    unfold g
    congr 2
    ring
  have hfinite := (hf.scale hr).shift y
  have he := (hfinite.hasSum.mul_left (2 * r))
  rwa [h', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at he

def slope (q : EndCut) (r x : ℝ) := 2 * r * q.k (r * x)

lemma slope_decay (q : EndCut) {r : ℝ} (hr : 0 < r) : Decay (slope q r) :=
  ((decay_k q).scale hr).mul _

lemma weighted_slope_decay (q : EndCut) {r : ℝ} (hr : 0 < r) :
    Decay fun x => x * slope q r x := by
  have h := ((decay_weighted q.k_tail).scale hr).mul 2
  convert h using 1
  funext x
  unfold slope; ring

lemma slope_sum (q : EndCut) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) (y : ℝ) :
    HasSum (fun l : ℤ => slope q r (y + 2 * l)) 1 := by
  rw [← q.k_mass]
  exact poisson (decay_k q) q.k_cont q.spectrum hr hr' y

lemma weighted_slope_sum (q : EndCut) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) (y : ℝ) :
    HasSum (fun l : ℤ => (y + 2 * l) * slope q r (y + 2 * l)) 0 := by
  have h := (poisson (decay_weighted q.k_tail) (continuous_id'.mul q.k_cont)
    q.spectrum_first hr hr' y).mul_left r⁻¹
  rw [q.k_first, mul_zero] at h
  refine h.congr_fun fun l => ?_
  unfold slope
  field_simp

end
end Halfspace.Noise.Round
