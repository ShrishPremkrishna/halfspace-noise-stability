import Noise.RoundBand
import Noise.RoundLat

/-! The lattice scale and the fourth mass on the light coordinates. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology

variable {n : ℕ → ℕ} {s : EndSeq n}

/-- A rounded endpoint sequence. -/
structure Data (s : EndSeq n) where
  L : WeakLat n
  w : ∀ m, Fin (n m) → ℝ
  ρ : ℕ → ℝ
  R : ℝ
  ratio : ℝ
  rpos : 0 ≤ R
  lpos : 0 < ratio
  pos : ∀ m, 0 < ρ m
  norm : ∀ m, dot (w m) (w m) ≤ R ^ 2
  half : ∀ m i, |w m i| ≤ 1 / 2
  perp : ∀ m, dot (w m) (L.kr m + w m) = 0
  eq : ∀ m, s.a m = ρ m • (L.kr m + w m)
  scale : Tendsto (fun m => ρ m / s.b m) atTop (𝓝 ratio)
  root : Tendsto (fun m => √(L.N m) * ρ m) atTop (𝓝 1)

def Data.comp (d : Data s) (φ : ℕ → ℕ) (hφ : StrictMono φ) : Data (s.comp φ hφ) where
  L := d.L.comp φ hφ
  w m := d.w (φ m)
  ρ := d.ρ ∘ φ
  R := d.R
  ratio := d.ratio
  rpos := d.rpos
  lpos := d.lpos
  pos m := d.pos (φ m)
  norm m := d.norm (φ m)
  half m := d.half (φ m)
  perp m := d.perp (φ m)
  eq m := d.eq (φ m)
  scale := d.scale.comp hφ.tendsto_atTop
  root := d.root.comp hφ.tendsto_atTop

theorem Data.zero (d : Data s) : Tendsto d.ρ atTop (𝓝 0) := by
  have h := d.scale.mul (b_zero s)
  rw [mul_zero] at h
  exact h.congr fun m => div_mul_cancel₀ _ (s.b_pos m).ne'

lemma int_error {x y : ℝ} {k : ℤ} (h : x = k + y) : x ^ 2 ≤ x ^ 4 + 2 * |x| * |y| := by
  rcases le_total 1 |x| with hx | hx
  · have h1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; exact one_le_pow₀ hx
    nlinarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
  have h2 : |x| * (1 - |x|) ≤ |y| := by
    by_cases hk : k = 0
    · simp only [hk, Int.cast_zero, zero_add] at h
      rw [h]; nlinarith [sq_nonneg |y|]
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h3 : |(k : ℝ)| ≤ |x| + |y| := by
      rw [show (k : ℝ) = x - y by linarith]; exact abs_sub _ _
    nlinarith [abs_nonneg x]
  have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg x)
  have h4 := mul_nonneg (sq_nonneg x) (sq_nonneg (1 - |x|))
  nlinarith [sq_abs x, congrArg (fun z : ℝ => z ^ 2) (sq_abs x)]

lemma light_entry {a ρ w : ℝ} {k : ℤ} (hρ : 0 < ρ) (ha : a = ρ * (k + w)) :
    a ^ 2 ≤ a ^ 4 / ρ ^ 2 + 2 * ρ * (|a| * |w|) := by
  have h := int_error (x := a / ρ) (y := w) (k := k) (by rw [ha]; field_simp)
  rw [abs_div, abs_of_pos hρ] at h
  field_simp at h ⊢
  linarith

theorem Data.light (d : Data s) (m : ℕ) :
    1 - √(s.ell m) - s.ell m - 2 * d.ρ m * d.R ≤ s.L m / d.ρ m ^ 2 := by
  let a := s.a m
  let w := d.w m
  have hρ := d.pos m
  have hcs : ∑ i ∈ s.light m, |a i| * |w i| ≤ d.R := by
    refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) d.rpos
    simp only [sq_abs]
    have ha : ∑ i ∈ s.light m, a i ^ 2 ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans_eq (s.unit m)
    have hw : ∑ i ∈ s.light m, w i ^ 2 ≤ d.R ^ 2 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans ?_
      rw [← dot_self_eq]; exact d.norm m
    exact (mul_le_mul ha hw (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [sub_le_iff_le_add]
  refine (s.light_mass m).trans ?_
  calc
    _ ≤ ∑ i ∈ s.light m, (a i ^ 4 / d.ρ m ^ 2 + 2 * d.ρ m * (|a i| * |w i|)) := by
      refine sum_le_sum fun i _ => light_entry (k := d.L.k m i) hρ ?_
      exact congrFun (d.eq m) i
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity))

theorem Data.light_lower (d : Data s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 - ε ≤ s.L m / d.ρ m ^ 2 := by
  have h : Tendsto (fun m => 1 - √(s.ell m) - s.ell m - 2 * d.ρ m * d.R) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub s.ell_zero.sqrt).sub s.ell_zero).sub
      ((d.zero.const_mul 2).mul_const d.R)
  filter_upwards [h.eventually (le_mem_nhds (show 1 - ε < 1 by linarith))] with m hm
  exact hm.trans (d.light m)

theorem Data.le_one (d : Data s) : d.ratio ≤ 1 := by
  have h : Tendsto (fun m => (1 - √(s.ell m) - s.ell m - 2 * d.ρ m * d.R) *
      (d.ρ m / s.b m) ^ 2) atTop (𝓝 (d.ratio ^ 2)) := by
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub s.ell_zero.sqrt).sub s.ell_zero).sub
      ((d.zero.const_mul 2).mul_const d.R)).mul (d.scale.pow 2)
  suffices d.ratio ^ 2 ≤ 1 by nlinarith
  refine le_of_tendsto h (Eventually.of_forall fun m => ?_)
  refine (mul_le_mul_of_nonneg_right (d.light m) (sq_nonneg _)).trans ?_
  have hρ := d.pos m
  have hb := s.b_pos m
  rw [div_pow, div_mul_div_cancel₀ (by positivity), div_le_one (by positivity)]
  exact s.L_le m

end Halfspace.Noise.Round
