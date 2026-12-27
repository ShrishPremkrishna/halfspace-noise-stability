import Noise.AssembleCancel

/-! Assemble the lower square and cancel all terms linear in the fourth
mass of the rotated normal. -/
namespace Halfspace.Noise
open Real
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h C D r R : ℝ}

lemma range_jets (hR : 0 < R) (hR' : R < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ R → JetBound C r ∧ JetBound C (√r) := by
  obtain ⟨C,hc,h⟩ := gauss_derivatives R hR hR'
  have j (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ √R) : JetBound C v :=
    ⟨hc,hv,hv'.trans (sqrt_le_one.mpr hR'.le),fun s x i hi hi' => ((h v hv hv' s x).2 i hi hi').2⟩
  refine ⟨C,hc,fun r hr hr' => ⟨j r hr ?_, j _ (sqrt_nonneg _) (sqrt_le_sqrt hr')⟩⟩
  exact (le_sqrt hr hR.le).mpr (by nlinarith)

def noiseCross (a : Fin n → ℝ) (r : ℝ) :=
  Ex fun x => Real.sign (lin a x) * T (√r) (fun y => H (√r) 0 (lin (direction a) y)) x

lemma cross_error (a : Fin n → ℝ) (r : ℝ) :
    |noiseCross a r - mainTerm a r + cThird r * thirdTerm a r +
      cFourth r * mass4 (direction a) * fourthTerm a r| ≤
      Ex (fun x => |replacementError r 0 (direction a) x|) := by
  unfold noiseCross mainTerm thirdTerm fourthTerm
  rw [← Ex_mul_left, ← Ex_mul_left, ← Ex_sub, ← Ex_add, ← Ex_add]
  refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
  refine le_trans (le_of_eq (congrArg abs ?_)) (sign_prod_le (lin a x) _)
  unfold replacementError cThird cFourth
  ring

lemma scaled_third (p : RegularInput a h) (b : JetBound C r) (hr : 0 < r) (hr' : r < 1) :
    |cThird r * thirdTerm a r - cThird r * (mass4 (direction a) * constD r)| ≤
      10^18 * C * h * mass4 a * r := by
  have hh := p.pos
  have hC := b.pos
  have hβ := mass4_nonneg a
  refine scale_third hr hr' (by positivity) ?_
  exact (third_estimate gauss_coefficients p b hr').trans_eq (by ring)

lemma scaled_fourth (p : RegularInput a h) (b : JetBound C r) (hr : 0 < r) (hr' : r < 1) :
    |cFourth r * mass4 (direction a) * fourthTerm a r -
      cFourth r * mass4 (direction a) * constA r| ≤ 10^16 * C * h * mass4 a * r := by
  have hh := p.pos
  have hC := b.pos
  have hβ := mass4_nonneg a
  have hB := p.B
  have e := scale_fourth hr hr' (by positivity : 0 ≤ 30000*C*h) (mass4_nonneg (direction a))
    ((fourth_estimate p b).trans_eq (by ring))
  refine e.trans ?_
  linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ C*h*r by positivity),
    show 0 ≤ C*h*mass4 a*r by positivity]

/-- Group all constants that are uniform up to the chosen upper endpoint. -/
def lossConst (C D : ℝ) :=
  2 * D * 801 * 100000000000 + 2 * (10^20 + 10^18 + 10^16) * C + 10^20 * (6*C^2+2*C)

lemma square_lower (p : RegularInput a h) (b : JetBound C r) (bt : JetBound C (√r))
    (hr : 0 < r) (hr' : r < 1) (hD : 0 < D)
    (he : Ex (fun x => |replacementError r 0 (direction a) x|) ≤
      D * r * (801*h) * mass4 (direction a)) :
    G r + 2 * k0 * slope r * (√(W a) - k0) - lossConst C D * r * h * mass4 a ≤
      stab r (fun x => Real.sign (lin a x)) := by
  have hh := p.pos
  have ht : √r < 1 := by nlinarith [sq_sqrt hr.le, sqrt_nonneg r]
  have h0 := (abs_le.mp ((cross_error a r).trans (he.trans
    (mul_le_mul_of_nonneg_left p.B (by positivity))))).1
  have h1 := (abs_le.mp (main_estimate gauss_coefficients p b hr')).1
  have h2 := (abs_le.mp (scaled_third p b hr hr')).2
  have h3 := (abs_le.mp (scaled_fourth p b hr hr')).2
  have h4 := (abs_le.mp (square_estimate gauss_coefficients p bt ht)).2
  rw [sq_sqrt hr.le] at h4
  have h5 := congrArg (fun z => mass4 (direction a) * z) (cancel_fourth hr hr')
  have hsq := stab_square_bound (√r) (fun x => Real.sign (lin a x))
    (fun y => H (√r) 0 (lin (direction a) y))
  rw [sq_sqrt hr.le] at hsq
  change 2 * noiseCross a r - _ ≤ _ at hsq
  unfold lossConst
  linarith only [h0,h1,h2,h3,h4,h5,hsq]

theorem homogeneous_estimate (hR : 0 < R) (hR' : R < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ (r : ℝ), 0 < r → r ≤ R → ∀ (n : ℕ) (a : Fin n → ℝ) (h : ℝ),
      RegularInput a h →
      G r + slope r * (W a - 2/π - (√(W a)-k0)^2) - L * r * h * mass4 a ≤
        stab r (fun x => Real.sign (lin a x)) := by
  obtain ⟨C,hC,hj⟩ := range_jets hR hR'
  obtain ⟨D,hD,he⟩ := conditional_replacement hR hR'
  refine ⟨lossConst C D, by unfold lossConst; positivity, fun r hr hr' n a h p => ?_⟩
  obtain ⟨b,bt⟩ := hj r hr.le hr'
  have hh := p.pos
  have e := he r hr hr' n _ p.unit_u (801*h) (by positivity) p.max_u 0
  refine le_trans (le_of_eq ?_) (square_lower p b bt hr (hr'.trans_lt hR') hD e)
  rw [← k0_sq]
  linear_combination -slope r * sq_sqrt (W_nonneg a)

end
end Halfspace.Noise
