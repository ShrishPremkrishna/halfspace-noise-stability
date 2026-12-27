import Noise.AssembleSquare
import Half.ZMain

/-! The positive first-level surplus dominates both remaining errors. -/
namespace Halfspace.Noise
open Real
noncomputable section

lemma slope_ge {r : ℝ} (hr : 0 < r) (hr' : r < 1) : r ≤ slope r := by
  have hp : 0 < 1-r^2 := by nlinarith
  rw [slope, le_div_iff₀ (sqrt_pos.mpr hp)]
  exact mul_le_of_le_one_right hr.le (sqrt_le_one.mpr (by linarith [sq_nonneg r]))

lemma homogeneous_gain {n : ℕ} {a : Fin n → ℝ} {h : ℝ}
    (p : RegularInput a h) (hs : h ≤ 1/10^20) (hne : ∀ x, lin a x ≠ 0) :
    1/10^8 * mass4 a ≤ W a - 2/π - (√(W a) - k0)^2 := by
  have hW : 2/π + 1/10^7 * mass4 a ≤ W a :=
    regular_halfspaces_3000 n a p.unit (fun i => (p.bound i).trans p.small) hne
  have he := pow_le_pow_left₀ (abs_nonneg _) (sqrt_W_close a p.unit) 2
  rw [sq_abs] at he
  have hm := mul_le_mul_of_nonneg_right (p.beta'.trans hs) (mass4_nonneg a)
  linarith only [hW, he, hm, mass4_nonneg a]

theorem homogeneous_compact {R : ℝ} (hR : 0 < R) (hR' : R < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ (n : ℕ) (a : Fin n → ℝ),
      (∑ i, a i^2) = 1 → (∀ i, |a i| ≤ η) → (∀ x, lin a x ≠ 0) →
        G r < stab r (fun x => Real.sign (lin a x)) := by
  obtain ⟨L,hL,he⟩ := homogeneous_estimate hR hR'
  let η := min ((1:ℝ)/10^20) ((1/10^9)/L)
  have hη : 0 < η := by unfold η; positivity
  have h1 : η ≤ 1/10^20 := min_le_left _ _
  have h2 : L * η ≤ 1/10^9 := by
    rw [mul_comm, ← le_div_iff₀ hL]
    exact min_le_right _ _
  refine ⟨η,hη,fun r hr hr' n a ha hd hne => ?_⟩
  have p : RegularInput a η := ⟨ha,hd,hη,h1.trans (by norm_num)⟩
  have hb := mass4_pos a ha
  have hs := slope_ge hr (hr'.trans_lt hR')
  have h3 := mul_le_mul hs (homogeneous_gain p h1 hne) (by positivity) (hr.le.trans hs)
  have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ r * mass4 a by positivity)
  refine lt_of_lt_of_le ?_ (he r hr hr' n a η p)
  linarith only [h3,h4,mul_pos hr hb]

end
end Halfspace.Noise
