import Half.Resonance
import Noise.EndSplit

/-! Select a single resonance on the endpoint scale, without using the full fourth moment. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
variable {n : ℕ → ℕ} (s : EndSeq n)

lemma b_zero : Tendsto s.b atTop (𝓝 0) := by
  unfold EndSeq.b
  simpa using s.d_zero.mul s.ell_zero.sqrt

lemma small_bits : ∀ᶠ m in atTop, 1 / 2 ≤ endMass (s.a m) (2 * s.b m) := by
  filter_upwards [s.ell_zero.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with m hm
  linarith [s.small_mass m]

lemma small_distance {N : ℕ} {a : Fin N → ℝ} {b t : ℝ}
    (hm : 1 / 2 ≤ endMass a (2 * b)) (ht : 2 * b * |t| ≤ 1) :
    |t| / 2 ≤ D a t := by
  let I := univ.filter fun i => |a i| ≤ 2 * b
  have e : ∑ i ∈ I, dpi (t * a i) ^ 2 = t ^ 2 * endMass a (2 * b) := by
    unfold endMass
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (abs_nonneg t)
    rw [dpi_eq (by rw [abs_mul]; linarith [pi_gt_three]), sq_abs, mul_pow]
  refine le_of_sq_le_sq ?_ (zero_le_D _ _)
  rw [D_sq_eq, div_pow, sq_abs]
  calc
    _ ≤ t ^ 2 * endMass a (2 * b) := by nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg t)]
    _ ≤ _ := by
      rw [← e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ I) fun _ _ _ => sq_nonneg _

lemma far (R : ℝ) : ∀ᶠ m in atTop, ∀ t, D (s.a m) t ≤ R → 2 * R < t → 1 ≤ 2 * s.b m * t := by
  filter_upwards [small_bits s] with m hm t hD ht
  by_contra! hf
  have ht0 : 0 < t := by linarith [zero_le_D (s.a m) t]
  rw [← abs_of_pos ht0] at hf
  linarith [small_distance hm hf.le, le_abs_self t]

def Sep (t : ℕ → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u, 0 ≤ u → u ≤ t m → D (s.a m) u ≤ R → u ≤ C ∨ t m - u ≤ C

theorem exists_sep (M : ℕ) : ∀ (n : ℕ → ℕ) (s : EndSeq n) (t : ℕ → ℝ) (R : ℝ),
    (∀ m, D (s.a m) (t m) ≤ R) → (∀ m, 1 ≤ 2 * s.b m * t m) → (∀ m, 2 * s.b m * t m ≤ M) →
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (t' : ℕ → ℝ) (R' : ℝ),
      (∀ m, D (s.a (φ m)) (t' m) ≤ R') ∧ (∀ m, 1 ≤ 2 * s.b (φ m) * t' m) ∧
      (∀ m, 2 * s.b (φ m) * t' m ≤ M) ∧ Sep (s.comp φ hφ) t' := by
  induction M with
  | zero =>
    intro n s t R _ h2 h3
    have h := h3 0
    norm_num at h
    linarith [h2 0]
  | succ M ih =>
    intro n s t R h1 h2 h3
    by_cases hs : Sep s t
    · exact ⟨id, strictMono_id, t, R, h1, h2, h3, hs⟩
    unfold Sep at hs
    push Not at hs
    obtain ⟨R1, hR1⟩ := hs
    have key : ∃ᶠ m in atTop, (∃ u, D (s.a m) u ≤ R + |R1| ∧ 1 ≤ 2 * s.b m * u ∧ 2 * s.b m * u ≤ M) := by
      refine ((hR1 (2 * (R + |R1|))).and_eventually (far s (R + |R1|))).mono ?_
      rintro m ⟨⟨u, _, _, u2, u3, u4⟩, hf⟩
      have R0 : 0 ≤ R := (zero_le_D _ _).trans (h1 m)
      have h5 := hf u (by linarith [le_abs_self R1]) u3
      have h6 := hf (t m - u) ((D_sub_le _ _ _).trans (add_le_add (h1 m) (u2.trans (le_abs_self _)))) u4
      refine ⟨u, by linarith [le_abs_self R1], h5, ?_⟩
      have h7 := h3 m
      push_cast at h7
      linarith
    obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop key
    choose t' g1 g2 g3 using h4
    obtain ⟨ψ, hψ, t'', R', k1, k2, k3, k4⟩ := ih _ (s.comp φ hφ) t' _ g1 g2 g3
    refine ⟨φ ∘ ψ, hφ.comp hψ, t'', R', k1, k2, fun m => (k3 m).trans (by push_cast; linarith), k4⟩

def Nonresonant : Prop :=
  ∀ M R : ℝ, ∀ᶠ m in atTop, ∀ t : ℝ, 1 ≤ 2 * s.b m * t → 2 * s.b m * t ≤ M → R < D (s.a m) t

structure Peak where
  t : ℕ → ℝ
  R : ℝ
  τ : ℝ
  lower : 1 / 2 ≤ τ
  dist : ∀ m, D (s.a m) (t m) ≤ R
  top : Tendsto t atTop atTop
  lim : Tendsto (fun m => s.b m * t m) atTop (𝓝 τ)
  sep : Sep s t

theorem peak_of_resonant (hr : ¬ Nonresonant s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (Peak (s.comp φ hφ)) := by
  unfold Nonresonant at hr
  push Not at hr
  obtain ⟨M, R, hR⟩ := hr
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop hR
  choose u hu hu' hud using h
  obtain ⟨B, hB⟩ := exists_nat_gt M
  obtain ⟨ψ, hψ, t, C, ht, ht1, ht2, hs⟩ := exists_sep B _ (s.comp φ hφ) u R hud hu
    (fun m => (hu' m).trans hB.le)
  let z := (s.comp φ hφ).comp ψ hψ
  have htop : Tendsto t atTop atTop := by
    rw [tendsto_atTop]
    intro c
    have hlim := (b_zero z).const_mul (2 * c)
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually_le_const zero_lt_one] with m hm
    have h1 : 1 ≤ 2 * z.b m * t m := ht1 m
    exact le_of_mul_le_mul_left (by linarith : (2 * z.b m) * c ≤ (2 * z.b m) * t m) (by have := z.b_pos m; positivity)
  have hI : ∀ m, z.b m * t m ∈ Set.Icc (1 / 2 : ℝ) B := by
    intro m
    have h1 : 1 ≤ 2 * z.b m * t m := ht1 m
    have h2 : 2 * z.b m * t m ≤ B := ht2 m
    constructor <;> linarith
  obtain ⟨τ, hτ, χ, hχ, hlim⟩ := isCompact_Icc.tendsto_subseq hI
  refine ⟨φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), ⟨⟨t ∘ χ, C, τ, hτ.1, fun m => ht (χ m),
    htop.comp hχ.tendsto_atTop, hlim, ?_⟩⟩⟩
  exact fun R => (hs R).imp fun _ h => hχ.tendsto_atTop.eventually h

end Halfspace.Noise.Round
