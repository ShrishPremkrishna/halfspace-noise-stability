import Noise.KernelLift

/-! Threshold reduction, adapted from Half.Threshold, retaining arbitrary control
of the shift and comparing the complete noise stability of the normalized lift. -/

namespace Halfspace.Noise
open Real Finset Filter
noncomputable section
variable {n : ℕ}

theorem threshold_shift (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s' : ℝ, |s' - s| < ε ∧ (∀ x, lin a x ≠ s') ∧
      threshold a s b = fun x => Real.sign (lin a x - s') := by
  obtain ⟨τ, hτ, hετ, hτ'⟩ : ∃ τ > 0, τ < ε ∧ ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
    have : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ x : Cube n, lin a x ≠ s → τ < |lin a x - s| := by
      rw [eventually_all]
      intro x
      by_cases hx : lin a x = s
      · exact Eventually.of_forall fun τ h => absurd hx h
      · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hx))] with τ hτ _ using hτ.2
    obtain ⟨τ, h1, h2⟩ := (this.and (Ioo_mem_nhdsGT hε)).exists
    exact ⟨τ, h2.1, h2.2, h1⟩
  have hf : ∀ x, (if lin a x = s then b else Real.sign (lin a x - s)) = Real.sign (lin a x - (s - b * τ)) := fun x => by
    have e : lin a x - (s - b * τ) = (lin a x - s) + b * τ := by ring
    rw [e]
    split_ifs with hx
    · rw [hx, sub_self, zero_add]
      rcases hb with rfl | rfl
      · rw [Real.sign_of_pos (by linarith)]
      · rw [Real.sign_of_neg (by linarith)]
    · have h1 := hτ' x hx
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hx) with h2 | h2
      · rw [abs_of_neg h2] at h1
        rw [Real.sign_of_neg h2, Real.sign_of_neg (by rcases hb with rfl | rfl <;> linarith)]
      · rw [abs_of_pos h2] at h1
        rw [Real.sign_of_pos h2, Real.sign_of_pos (by rcases hb with rfl | rfl <;> linarith)]
  have hne : ∀ x, lin a x ≠ s - b * τ := fun x hx => by
    by_cases h0 : lin a x = s
    · rw [h0] at hx
      have : b * τ = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
      · linarith
    · have h1 := hτ' x h0
      rw [hx, show s - b * τ - s = -(b * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ] at h1
      rcases hb with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1
  refine ⟨s - b * τ, ?_, hne, funext hf⟩
  rw [show s - b * τ - s = -(b * τ) by ring, abs_neg, abs_mul, abs_of_pos hτ]
  rcases hb with rfl | rfl <;> simpa

theorem strict_lift (a : Fin n → ℝ) (s : ℝ) {δ : ℝ}
    (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ δ) (h : |s| ≤ δ) (hs : ∀ x, lin a x ≠ s) :
    ∃ u : Fin (n + 1) → ℝ, (∑ i, u i ^ 2) = 1 ∧ (∀ i, |u i| ≤ δ) ∧
      (∀ x, lin u x ≠ 0) ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        stab ρ (fun x => Real.sign (lin u x)) ≤ stab ρ (fun x => Real.sign (lin a x - s)) := by
  set v : Fin (n + 1) → ℝ := Fin.cons (-s) a with hv
  have hdot : dot v v = 1 + s ^ 2 := by rw [hv, dot_cons, dot_self_eq, ha]; ring
  have h1 : 0 < 1 + s ^ 2 := by positivity
  have hr := sqrt_pos.2 h1
  set r := (√(1 + s ^ 2))⁻¹ with hrd
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (one_le_sqrt.2 (by linarith [sq_nonneg s]))
  have e : ∑ i, (r • v) i ^ 2 = 1 := by
    rw [← dot_self_eq, dot_smul_left, dot_smul_right, hdot, hrd]
    nth_rw 3 [← mul_self_sqrt h1.le]; field_simp
  have hmax : ∀ i, |(r • v) i| ≤ δ := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr0]
    have : |v i| ≤ δ := by
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [hv] using h
      · simpa [hv] using hd i
    calc _ ≤ 1 * |v i| := by gcongr
      _ ≤ _ := by rw [one_mul]; exact this
  have hne : ∀ x, lin (r • v) x ≠ 0 := fun x => by
    rw [lin_smul]
    refine mul_ne_zero hr0.ne' ?_
    have h2 : lin v x = -s * sg (x 0) + lin a (Fin.tail x) := by
      have := lin_cons v (x 0) (Fin.tail x)
      rw [Fin.cons_self_tail] at this
      rw [this]; simp [hv]
    rw [h2]
    cases x 0
    · have := hs (neg (Fin.tail x))
      rw [lin_neg] at this
      simp only [sg]; intro h3; apply this; simp at h3; linarith
    · have := hs (Fin.tail x)
      simp only [sg]; intro h3; apply this; simp at h3; linarith
  refine ⟨r • v, e, hmax, hne, fun ρ hρ hρ' => ?_⟩
  rw [stab_sign_smul _ _ hr0, hv, ← lift_sign]
  exact stab_lift_le hρ hρ' _

theorem threshold_lift (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1)
    {δ : ℝ} (ha : ∑ i, a i ^ 2 = 1) (hd : ∀ i, |a i| ≤ δ) (hs : |s| < δ) :
    ∃ u : Fin (n + 1) → ℝ, (∑ i, u i ^ 2) = 1 ∧ (∀ i, |u i| ≤ δ) ∧
      (∀ x, lin u x ≠ 0) ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        stab r (fun x => Real.sign (lin u x)) ≤ stab r (threshold a s b) := by
  obtain ⟨s', h, hne, hf⟩ := threshold_shift a s b hb (sub_pos.mpr hs)
  have h' : |s'| ≤ δ := by linarith [abs_sub_abs_le_abs_sub s' s]
  rw [hf]
  exact strict_lift a s' ha hd h' hne

end
end Halfspace.Noise
