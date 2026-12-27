import Noise.RoundDep

/-! Uniform approximation on an interval by sums of translated absolute values, constant outside. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section

def ramp (a h x : ℝ) := (|x - a| - |x - (a+h)| + h) / (2*h)

lemma ramp_left {a h x : ℝ} (hh : 0 < h) (hx : x ≤ a) : ramp a h x = 0 := by
  rw [ramp, abs_of_nonpos (by linarith : x - a ≤ 0),
    abs_of_nonpos (by linarith : x - (a + h) ≤ 0)]
  ring

lemma ramp_right {a h x : ℝ} (hh : 0 < h) (hx : a+h ≤ x) : ramp a h x = 1 := by
  rw [ramp, abs_of_nonneg (by linarith : 0 ≤ x - a),
    abs_of_nonneg (by linarith : 0 ≤ x - (a + h))]
  field_simp
  ring

lemma ramp_mem {a h x : ℝ} (hh : 0 < h) (hl : a ≤ x) (hr : x ≤ a+h) :
    0 ≤ ramp a h x ∧ ramp a h x ≤ 1 := by
  rw [ramp, abs_of_nonneg (by linarith : 0 ≤ x - a),
    abs_of_nonpos (by linarith : x - (a + h) ≤ 0)]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_le_one (by positivity)]; linarith

variable (P : (ℝ → ℝ) → Prop) (const : ∀ a : ℝ, P fun _ => a)
  (step : ∀ g, P g → ∀ a h c : ℝ, P fun y => g y + c * ramp a h y)

include const step in
lemma grid (F : ℝ → ℝ) (hF : Continuous F) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ g, P g ∧ (∀ y ≤ -R, g y = F (-R)) ∧ (∀ y ≥ R, g y = F R) ∧
      ∀ y ∈ Set.Icc (-R) R, |F y - g y| ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (-R) R) hF.continuousOn) ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * R / δ)
  have hn : 0 < (N : ℝ) := (by positivity : 0 < 2 * R / δ).trans hN
  let h := 2 * R / N
  have hh : 0 < h := by unfold h; positivity
  have hh' : h < δ := by unfold h; rw [div_lt_iff₀ hn, mul_comm δ, ← div_lt_iff₀ hδ]; exact hN
  let A := fun i : ℕ => -R + i * h
  have he : A N = R := by unfold A h; field_simp; ring
  have hl (i : ℕ) : -R ≤ A i := le_add_of_nonneg_right (by positivity)
  have hr (i : ℕ) (hi : i ≤ N) : A i ≤ R := by
    calc A i ≤ A N := by unfold A; gcongr
         _ = R := he
  suffices ∀ i : ℕ, i ≤ N → ∃ g, P g ∧ (∀ y ≤ -R, g y = F (-R)) ∧
      (∀ y ≥ A i, g y = F (A i)) ∧ ∀ y ∈ Set.Icc (-R) (A i), |F y - g y| ≤ ε by
    simpa only [he] using this N le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    simp only [A, Nat.cast_zero, zero_mul, add_zero]
    refine ⟨fun _ => F (-R), const _, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro y hy
    rw [le_antisymm hy.2 hy.1, sub_self, abs_zero]
    exact hε.le
  | succ i ih =>
    intro hi
    obtain ⟨g, hg, g₁, g₂, g₃⟩ := ih (by omega)
    have hs : A (i+1) = A i + h := by unfold A; push_cast; ring
    refine ⟨_, step g hg (A i) h (F (A (i+1)) - F (A i)), ?_, ?_, ?_⟩
    · intro y hy
      rw [ramp_left hh (hy.trans (hl i)), mul_zero, add_zero, g₁ y hy]
    · intro y hy
      rw [ramp_right hh (show A i + h ≤ y by rwa [← hs]), g₂ y (by linarith)]
      ring
    intro y hy
    rcases le_total y (A i) with ha | ha
    · rw [ramp_left hh ha, mul_zero, add_zero]
      exact g₃ _ ⟨hy.1, ha⟩
    rw [g₂ _ ha]
    have hb : y ≤ A i + h := by rw [← hs]; exact hy.2
    have hy' : y ∈ Set.Icc (-R) R := ⟨hy.1, hy.2.trans (hr _ hi)⟩
    have e1 : |F y - F (A i)| ≤ ε := by
      rw [← Real.dist_eq]
      exact (hd y hy' (A i) ⟨hl _, hr _ (by omega)⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
    have e2 : |F y - F (A (i+1))| ≤ ε := by
      rw [← Real.dist_eq]
      exact (hd y hy' (A (i+1)) ⟨hl _, hr _ hi⟩ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).le
    obtain ⟨h0,h1⟩ := ramp_mem hh ha hb
    let z := ramp (A i) h y
    have h0' : 0 ≤ 1 - z := sub_nonneg.mpr h1
    rw [show F y - (F (A i) + (F (A (i + 1)) - F (A i)) * ramp (A i) h y) =
        (1-z) * (F y - F (A i)) + z * (F y - F (A (i+1))) by unfold z; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h0', abs_of_nonneg (show 0 ≤ z from h0)]
    exact (add_le_add (mul_le_mul_of_nonneg_left e1 h0') (mul_le_mul_of_nonneg_left e2 h0)).trans_eq
      (by ring)

include const step in
lemma weighted_grid (F : ℝ → ℝ) (hF : Continuous F) {B : ℝ} (hB : 0 < B)
    (hg : ∀ x, |F x| ≤ B * (1 + |x|)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, P g ∧ ∀ y, |F y - g y| ≤ ε * (1 + y ^ 2) := by
  let R := 4 * B / ε + 1
  have hr : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  have hR : 0 < R := by linarith
  obtain ⟨g, hp, gl, gr, ge⟩ := grid P const step F hF hR hε
  refine ⟨g, hp, fun y => ?_⟩
  rcases le_total |y| R with h|h
  · exact (ge y (abs_le.mp h)).trans (le_mul_of_one_le_right hε.le
      (le_add_of_nonneg_right (sq_nonneg _)))
  have hgy : |g y| ≤ B * (1 + |y|) := by
    rcases le_total y 0 with hy|hy
    · rw [abs_of_nonpos hy] at h
      rw [gl _ (by linarith)]
      refine (hg _).trans ?_
      rw [abs_neg, abs_of_pos hR, abs_of_nonpos hy]; gcongr
    · rw [abs_of_nonneg hy] at h
      rw [gr _ h]
      refine (hg _).trans ?_
      rw [abs_of_pos hR, abs_of_nonneg hy]; gcongr
  have h₁ : 4 * B / ε ≤ |y| := (le_add_of_nonneg_right zero_le_one).trans h
  rw [div_le_iff₀ hε] at h₁
  refine (abs_sub _ _).trans ((add_le_add (hg y) hgy).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg y),
    mul_le_mul_of_nonneg_left (hr.trans h) hB.le, congrArg (ε * ·) (sq_abs y)]

end
end Halfspace.Noise.Round
