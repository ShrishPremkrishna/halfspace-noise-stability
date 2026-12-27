import Noise.RoundResidual

/-! The endpoint inequality in units κ²ρ²/(2d). -/

namespace Halfspace.Noise.Round
open Real Filter Topology Finset
noncomputable section
variable {n : ℕ → ℕ} {s : EndSeq n} {q : EndCut}

namespace Data
variable (d : Data s)

def unit (m : ℕ) := k0 ^ 2 * d.ρ m ^ 2 / (2 * s.d m)
def pr (q : EndCut) (v : ∀ m, Fin (n m) → ℝ) (m : ℕ) :=
  s.proj q v m / (k0 * d.ρ m)

lemma unit_pos (m : ℕ) : 0 < d.unit m :=
  div_pos (mul_pos (pow_pos k0_pos _) (pow_pos (d.pos m) _)) (mul_pos zero_lt_two (s.d_pos m))

lemma unit_limit : Tendsto (fun m => d.unit m / s.scale m) atTop (𝓝 (k0^2 * d.ratio^2 / 2)) := by
  refine (((d.scale.pow 2).const_mul (k0^2)).div_const 2).congr fun m => ?_
  rw [unit, EndSeq.scale, div_pow, s.b_sq]
  have hd := s.d_pos m
  have := s.ell_pos m
  field_simp

lemma lower {u v : ℕ → ℝ} (h : s.Lower u v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, v m / d.unit m - ε ≤ u m / d.unit m := by
  let K := k0^2 * d.ratio^2 / 2
  have hK : 0 < K := by have hκ := k0_pos; have := d.lpos; unfold K; positivity
  filter_upwards [h (ε * (K/2)) (by positivity), d.unit_limit.eventually
    (le_mem_nhds (half_lt_self hK))] with m h₁ h₂
  rw [le_div_iff₀ (s.scale_pos m)] at h₂
  rw [sub_le_iff_le_add, div_le_iff₀ (d.unit_pos m), add_mul,
    div_mul_cancel₀ _ (d.unit_pos m).ne']
  unfold K at h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hε.le]

lemma gain_lower (h : Inputs q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 6 - ε ≤ s.gain q m / d.unit m := by
  filter_upwards [d.lower (h.smooth.light s) (half_pos hε), d.light_lower ε hε] with m hg hl
  rw [← k0_sq, unit] at hg
  have he : k0^2 * s.L m / (12 * s.d m) / (k0^2 * d.ρ m ^ 2 / (2 * s.d m)) =
      s.L m / d.ρ m ^ 2 / 6 := by
    have hκ := k0_pos
    have hρ := d.pos m
    have hd := s.d_pos m
    field_simp
    ring
  rw [he] at hg
  unfold unit
  linarith

lemma cross_lower (h : Inputs q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 3 - d.deficit m - ε ≤ s.cross q m / d.unit m := by
  have h₁ : s.Lower (s.cross q) (fun m => k0 / s.d m * Ex (fun x => s.res q m x * s.S m x)) := by
    intro e he
    filter_upwards [(h.cross s).eventually (le_mem_nhds (neg_lt_zero.mpr he))] with m hm
    rw [le_div_iff₀ (s.scale_pos m)] at hm
    linarith
  have hk := k0_pos
  filter_upwards [d.lower h₁ (half_pos hε), (d.res_limit q).eventually
    (le_mem_nhds (neg_lt_zero.mpr (show 0 < k0 * ε / 4 by positivity)))] with m hc hr
  let A := Ex (fun x => s.res q m x * s.S m x)
  have he : k0 / s.d m * A / d.unit m = 2 * (A / d.ρ m ^ 2) / k0 := by
    have hρ := d.pos m
    have hd := s.d_pos m
    unfold unit
    field_simp
  rw [he] at hc
  apply le_trans _ hc
  rw [le_sub_iff_add_le, le_div_iff₀ hk]
  unfold A
  linarith

lemma inequality (h : Inputs q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 2 - d.deficit m + s.energy q m / d.unit m ≤ ε := by
  filter_upwards [d.gain_lower h (half_pos hε), d.cross_lower h (half_pos hε)] with m hg hc
  have hf := div_nonpos_of_nonpos_of_nonneg (failure q s m) (d.unit_pos m).le
  rw [add_div, add_div] at hf
  linarith

lemma no_test (h : Inputs q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 2 - d.deficit m ≤ ε := by
  filter_upwards [d.inequality h hε] with m hm
  exact (le_add_of_nonneg_right (div_nonneg (energy_pos q s m) (d.unit_pos m).le)).trans hm

lemma one_test (h : Inputs q) {v : ∀ m, Fin (n m) → ℝ} (hv : s.Test v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 2 - d.deficit m + d.pr q v m ^ 2 ≤ ε := by
  filter_upwards [d.inequality h (half_pos hε), d.lower (h.proj.one s v hv) (half_pos hε)] with m h1 h2
  have he : s.proj q v m ^ 2 / (2 * s.d m) / d.unit m = d.pr q v m ^ 2 := by
    unfold unit pr
    have hd := s.d_pos m
    have hρ := d.pos m
    have hκ := k0_pos
    field_simp
  rw [he] at h2
  linarith

lemma two_test (h : Inputs q) {v w : ∀ m, Fin (n m) → ℝ} (hv : s.Test v) (hw : s.Test w)
    (ho : Tendsto (fun m => dot (v m) (w m)) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, 1 / 2 - d.deficit m + d.pr q v m ^ 2 + d.pr q w m ^ 2 ≤ ε := by
  filter_upwards [d.inequality h (half_pos hε), d.lower (h.proj.two s v w hv hw ho) (half_pos hε)]
    with m h1 h2
  have he : (s.proj q v m ^ 2 + s.proj q w m ^ 2) / (2 * s.d m) / d.unit m =
      d.pr q v m ^ 2 + d.pr q w m ^ 2 := by
    unfold unit pr
    have hd := s.d_pos m
    have hρ := d.pos m
    have hκ := k0_pos
    field_simp
  rw [he] at h2
  linarith

end Data
end
end Halfspace.Noise.Round
