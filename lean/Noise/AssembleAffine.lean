import Noise.AssembleShift
import Noise.AssembleSquare

/-! The affine estimate uses only the short conditional replacement and
the unrotated normal. All constants are independent of the threshold. -/
namespace Halfspace.Noise
open Real
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h C t R : ℝ}

lemma affine_norm (ha : ∑ i, a i ^ 2 = 1) (hh : 0 < h) (hd : ∀ i, |a i| ≤ h)
    (b : JetBound C t) (s : ℝ) :
    |Ex (fun x => H t s (lin a x)^2) - normCurve t s| ≤ 60*C*h := by
  have hC := b.pos
  have ht := b.lo
  have ht' := b.hi
  have he := stein_comparison n a ha _ _ (by positivity) (b.norm_lip s)
  have hs : ∑ i, |a i|^3 ≤ h := (sum_abs_cube a ha).trans (sqrt_le_iff.mpr ⟨hh.le, X.fourth_le a ha hd⟩)
  refine he.trans ?_
  calc
    _ ≤ 30 * (2 * (C*1)) * h := by gcongr
    _ = _ := by ring

lemma affine_estimate (hR : 0 < R) (hR' : R < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ (r : ℝ), 0 ≤ r → r ≤ R → ∀ (n : ℕ) (a : Fin n → ℝ) (h : ℝ),
      (∑ i, a i ^ 2) = 1 → 0 < h → (∀ i, |a i| ≤ h) → ∀ s : ℝ,
      signCurve r s - L*h ≤ stab r (fun x => Real.sign (lin a x - s)) := by
  obtain ⟨C,hC,hj⟩ := range_jets hR hR'
  obtain ⟨D,hD,hq⟩ := conditional_short hR hR'
  refine ⟨2*(D+30*C+17)+60*C, by positivity, fun r hr hr' n a h ha hh hd s => ?_⟩
  obtain ⟨b,bt⟩ := hj _ hr hr'
  have ht : (√r)^2 < 1 := by rw [sq_sqrt hr]; exact hr'.trans_lt hR'
  have e := (abs_le.mp (affine_norm ha hh hd bt s)).2
  rw [norm_eq_sign ht, sq_sqrt hr] at e
  have he := (abs_le.mp (affine_cross ha hh hd b s)).1
  have hq' : |Ex (fun x => Real.sign (lin a x - s) *
        T (√r) (fun y => H (√r) s (lin a y)) x) -
      Ex (fun x => Real.sign (lin a x - s) * H r s (lin a x))| ≤ D*h := by
    rw [← Ex_sub]
    refine Ex_abs_bound fun x => ?_
    rw [← mul_sub]
    refine (sign_prod_le _ _).trans ((hq r hr hr' n a ha s x).trans ?_)
    have h1 : √(mass4 a) ≤ h := sqrt_le_iff.mpr ⟨hh.le, X.fourth_le a ha hd⟩
    exact mul_le_mul (mul_le_of_le_one_right hD.le b.hi) h1 (sqrt_nonneg _) hD.le
  have hs := stab_square_bound (√r) (fun x => Real.sign (lin a x - s))
    (fun y => H (√r) s (lin a y))
  rw [sq_sqrt hr] at hs
  linarith only [e, he, (abs_le.mp hq').1, hs]

theorem large_threshold_compact (hR : 0 < R) (hR' : R < 1) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : ℝ), 0 ≤ r → r ≤ R → ∀ (n : ℕ) (a : Fin n → ℝ),
      (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ δ) → ∀ s : ℝ, η ≤ |s| →
      G r < stab r (fun x => Real.sign (lin a x - s)) := by
  obtain ⟨ε,hε,hg⟩ := gauss_shift.2 R η hR hR' hη
  obtain ⟨L,hL,he⟩ := affine_estimate hR hR'
  have hd : 0 < ε/2/L := by positivity
  refine ⟨ε/2/L, hd, fun r hr hr' n a ha hb s hs => ?_⟩
  have h1 := hg r s hr hr' hs
  have h2 := he r hr hr' n a _ ha hd hb s
  rw [mul_div_cancel₀ _ hL.ne'] at h2
  linarith

end
end Halfspace.Noise
