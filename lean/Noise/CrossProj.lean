import Noise.CrossInt
import Noise.CrossGram

/-! EndProjections: one or two localized linear projections bound the residual energy. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ → ℕ}

theorem rate_zero (s : EndSeq n) : Tendsto (rate s) atTop (𝓝 0) := by
  have := (s.ell_zero.sqrt.add s.d_zero).add s.ell_zero
  rw [sqrt_zero, add_zero, add_zero] at this
  exact this

theorem g0_sq (x : ℝ) {d : ℝ} : g0 (x / (√2 * d)) ^ 2 = g0 (x / d) := by
  rw [g0, g0, ← exp_natCast_mul, div_pow, mul_pow, sq_sqrt (by norm_num)]
  congr 1; push_cast; ring

/-- Completing the square with one bounded form, asymptotically orthogonal to the normal. -/
theorem energy_lower (est : EndEstimates) (s : EndSeq n) (q : EndCut) (u : ∀ m, Fin (n m) → ℝ) {M : ℝ}
    (hu : ∀ m, dot (u m) (u m) ≤ M) (ho : Tendsto (fun m => dot (u m) (s.a m)) atTop (𝓝 0)) :
    s.Lower (s.energy q) (fun m => √2 * √(s.ell m) * s.proj q u m - s.scale m * dot (u m) (u m)) := by
  intro ε hε
  obtain ⟨K, hK, H⟩ := num_bound est q
  have hr : Tendsto (fun m => 2 * K * √M * rate s m) atTop (𝓝 0) := by
    simpa using (rate_zero s).const_mul (2 * K * √M)
  filter_upwards [mass_eventually est s, d_eventually s, gram_upper est s q u hu ho (half_pos hε),
    hr.eventually (ge_mem_nhds (half_pos hε))] with m h1 h2 h3 h4
  have hd := s.d_pos m
  have hl := s.ell_pos m
  have hb := s.b_pos m
  have hsl := sqrt_nonneg (s.ell m)
  have hls := sq_sqrt hl.le
  have hsM := sqrt_le_sqrt (hu m)
  set ρ := √(1 - 2 * s.d m ^ 2) with hρ
  have hρs : ρ ^ 2 = s.r m := sq_sqrt (s.r_pos m).le
  have k := stab_square_bound ρ (s.res q m)
    (fun y => √(s.ell m) * (lin (u m) y * g0 (s.S m y / (√2 * s.d m))))
  rw [hρs] at k
  have e1 : Ex (fun x => s.res q m x * T ρ (fun y => √(s.ell m) *
      (lin (u m) y * g0 (s.S m y / (√2 * s.d m)))) x) = √(s.ell m) *
      Ex (fun x => s.res q m x * T ρ (fun y => lin (u m) y * g0 (s.S m y / (√2 * s.d m))) x) := by
    rw [← Ex_mul_left]; exact Ex_congr fun x => by rw [T_mul']; ring
  have e2 : Ex (fun x => (√(s.ell m) * (lin (u m) x * g0 (s.S m x / (√2 * s.d m)))) ^ 2) =
      s.ell m * Ex (fun x => lin (u m) x ^ 2 * g0 (s.S m x / s.d m)) := by
    rw [← Ex_mul_left]; exact Ex_congr fun x => by rw [mul_pow, mul_pow, g0_sq, hls]
  rw [e1, e2] at k
  have b := (abs_le.mp (H s m h1 h2 (u m))).1
  change -_ ≤ _ - s.proj q u m / √2 at b
  change _ ≤ s.energy q m at k
  have b2 := mul_le_mul_of_nonneg_left b (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsl)
  have b3 := mul_le_mul_of_nonneg_left h3 hl.le
  have e3 : 2 * √(s.ell m) * (s.proj q u m / √2) = √2 * √(s.ell m) * s.proj q u m := by
    have : (2 : ℝ) = √2 * √2 := (mul_self_sqrt (by norm_num)).symm
    have h0 : √(2 : ℝ) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff h0]
    linear_combination (√(s.ell m) * s.proj q u m) * this
  have hR : 0 ≤ rate s m := by unfold rate; positivity
  have e4 : 2 * √(s.ell m) * (K * (s.b m * √(dot (u m) (u m))) * rate s m) ≤ s.scale m * (ε / 2) := by
    calc _ ≤ 2 * √(s.ell m) * (K * (s.b m * √M) * rate s m) := by gcongr
      _ = s.scale m * (2 * K * √M * rate s m) := by
        rw [b_eq, EndSeq.scale]; linear_combination (2 * K * s.d m * √M * rate s m) * hls
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (s.scale_pos m).le
  have e5 : s.ell m * (s.d m * (dot (u m) (u m) + ε / 2)) =
      s.scale m * dot (u m) (u m) + s.scale m * (ε / 2) := by rw [EndSeq.scale]; ring
  rw [mul_sub, e3, mul_neg] at b2
  linarith

theorem bdd_zero {x y : ℕ → ℝ} {C : ℝ} (hx : ∀ᶠ m in atTop, |x m| ≤ C)
    (hy : Tendsto y atTop (𝓝 0)) : Tendsto (fun m => x m * y m) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun m => C * |y m|) (hx.mono fun m hm => ?_) ?_
  · rw [norm_eq_abs, abs_mul]; gcongr
  · simpa using hy.abs.const_mul C

theorem proj_bound (est : EndEstimates) (s : EndSeq n) (q : EndCut) : ∃ C : ℝ, 0 < C ∧
    ∀ v : ∀ m, Fin (n m) → ℝ, (∀ᶠ m in atTop, dot (v m) (v m) ≤ 4) →
      ∀ᶠ m in atTop, |s.proj q v m / (√2 * s.b m)| ≤ C := by
  obtain ⟨C, hC, H⟩ := res_moment est q 0
  refine ⟨2 * C, by positivity, fun v hv => ?_⟩
  filter_upwards [hv, mass_eventually est s] with m h1 h2
  have hb := s.b_pos m
  have k := (H s m h2).2 (v m)
  simp only [pow_zero, mul_one] at k
  have k2 : |s.proj q v m| ≤ 2 * C * s.b m := by
    refine (abs_Ex_le _).trans ?_
    simp only [abs_mul]
    refine k.trans ?_
    have : √(dot (v m) (v m)) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hC hb).le]
  have h3 : 1 ≤ √(2 : ℝ) := one_le_sqrt.mpr (by norm_num)
  rw [abs_div, abs_of_pos (show 0 < √2 * s.b m by positivity), div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hC hb]

theorem proj_core (est : EndEstimates) (s : EndSeq n) (q : EndCut) (v w : ∀ m, Fin (n m) → ℝ)
    (hv : Tendsto (fun m => dot (v m) (v m)) atTop (𝓝 1))
    (hva : Tendsto (fun m => dot (v m) (s.a m)) atTop (𝓝 0))
    (hwa : Tendsto (fun m => dot (w m) (s.a m)) atTop (𝓝 0))
    (hvw : Tendsto (fun m => dot (v m) (w m)) atTop (𝓝 0))
    (hw : ∀ᶠ m in atTop, dot (w m) (w m) ≤ 4)
    (hw1 : Tendsto (fun m => (s.proj q w m / (√2 * s.b m)) ^ 2 * (dot (w m) (w m) - 1)) atTop (𝓝 0)) :
    s.Lower (s.energy q) (fun m => (s.proj q v m ^ 2 + s.proj q w m ^ 2) / (2 * s.d m)) := by
  classical
  obtain ⟨C, hC, hP⟩ := proj_bound est s q
  have hv4 : ∀ᶠ m in atTop, dot (v m) (v m) ≤ 4 := hv.eventually (ge_mem_nhds (by norm_num))
  let α (m : ℕ) := s.proj q v m / (√2 * s.b m)
  let β (m : ℕ) := s.proj q w m / (√2 * s.b m)
  have hα : ∀ᶠ m in atTop, |α m| ≤ C := hP v hv4
  have hβ : ∀ᶠ m in atTop, |β m| ≤ C := hP w hw
  let good (m : ℕ) : Prop := dot (v m) (v m) ≤ 4 ∧ dot (w m) (w m) ≤ 4 ∧ |α m| ≤ C ∧ |β m| ≤ C
  have hg : ∀ᶠ m in atTop, good m := by
    filter_upwards [hv4, hw, hα, hβ] with m h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  let u (m : ℕ) : Fin (n m) → ℝ := if good m then α m • v m + β m • w m else 0
  have hue : ∀ᶠ m in atTop, u m = α m • v m + β m • w m := hg.mono fun m hm => ite_eq_left hm
  have hu : ∀ m, dot (u m) (u m) ≤ 16 * C ^ 2 := fun m => by
    by_cases h : good m
    · rw [show u m = _ from ite_eq_left h]
      have k1 := dot_add_self (α m • v m) (β m • w m)
      have k2 := dot_sub_self (α m • v m) (β m • w m)
      have k3 := dot_self_nonneg (α m • v m - β m • w m)
      have a2 : α m ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.2.2.1 2
      have b2 : β m ^ 2 ≤ C ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h.2.2.2 2
      have f1 : dot (α m • v m) (α m • v m) ≤ C ^ 2 * 4 := by
        rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq]
        exact mul_le_mul a2 h.1 (dot_self_nonneg _) (sq_nonneg _)
      have f2 : dot (β m • w m) (β m • w m) ≤ C ^ 2 * 4 := by
        rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq]
        exact mul_le_mul b2 h.2.1 (dot_self_nonneg _) (sq_nonneg _)
      linarith
    · rw [show u m = 0 from ite_eq_right h]; simp; positivity
  have ho : Tendsto (fun m => dot (u m) (s.a m)) atTop (𝓝 0) := by
    have := (bdd_zero hα hva).add (bdd_zero hβ hwa)
    rw [add_zero] at this
    refine this.congr' (hue.mono fun m hm => ?_)
    beta_reduce
    rw [hm, dot_add_left, dot_smul_left, dot_smul_left]
  have sqb {x : ℕ → ℝ} (h : ∀ᶠ m in atTop, |x m| ≤ C) : ∀ᶠ m in atTop, |x m ^ 2| ≤ C ^ 2 :=
    h.mono fun m hm => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hm 2
  have hab : ∀ᶠ m in atTop, |2 * α m * β m| ≤ 2 * C * C := by
    filter_upwards [hα, hβ] with m h1 h2
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    gcongr
  have hn : Tendsto (fun m => α m ^ 2 * (dot (v m) (v m) - 1) + β m ^ 2 * (dot (w m) (w m) - 1) +
      2 * α m * β m * dot (v m) (w m)) atTop (𝓝 0) := by
    have := ((bdd_zero (sqb hα) (by simpa using hv.sub_const 1)).add hw1).add (bdd_zero hab hvw)
    simpa using this
  intro ε hε
  filter_upwards [energy_lower est s q u hu ho (ε / 2) (half_pos hε), hue,
    hn.eventually (ge_mem_nhds (half_pos hε))] with m h1 h2 h3
  have hd := s.d_pos m
  have hb := s.b_pos m
  have hsc := s.scale_pos m
  have hsl := sqrt_pos.mpr (s.ell_pos m)
  have h20 : 0 < √(2 : ℝ) := by positivity
  have h2s : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have pu : s.proj q u m = α m * s.proj q v m + β m * s.proj q w m := by
    rw [EndSeq.proj, EndSeq.proj, EndSeq.proj, ← Ex_mul_left, ← Ex_mul_left, ← Ex_add]
    refine Ex_congr fun x => ?_
    rw [h2, lin_add, lin_smul, lin_smul]; ring
  have du : dot (u m) (u m) = α m ^ 2 + β m ^ 2 + (α m ^ 2 * (dot (v m) (v m) - 1) +
      β m ^ 2 * (dot (w m) (w m) - 1) + 2 * α m * β m * dot (v m) (w m)) := by
    rw [h2, dot_add_self]
    simp only [dot_smul_left, dot_smul_right]; ring
  have pa : s.proj q v m = √2 * s.b m * α m := by simp only [α]; field_simp
  have pb : s.proj q w m = √2 * s.b m * β m := by simp only [β]; field_simp
  have hbs := s.b_sq m
  have eb : √(s.ell m) * s.b m = s.scale m := by
    rw [b_eq, EndSeq.scale]; linear_combination s.d m * sq_sqrt (s.ell_pos m).le
  have t1 : √2 * √(s.ell m) * s.proj q u m = 2 * s.scale m * (α m ^ 2 + β m ^ 2) := by
    rw [pu, pa, pb, ← eb]
    linear_combination (√(s.ell m) * s.b m * (α m ^ 2 + β m ^ 2)) * h2s
  have t2 : (s.proj q v m ^ 2 + s.proj q w m ^ 2) / (2 * s.d m) = s.scale m * (α m ^ 2 + β m ^ 2) := by
    rw [pa, pb, div_eq_iff (by positivity), mul_pow, mul_pow, mul_pow, mul_pow, h2s, hbs, EndSeq.scale]
    ring
  rw [t1, du] at h1
  rw [t2]
  nlinarith [mul_le_mul_of_nonneg_left h3 hsc.le]

end
end Halfspace.Noise.Cross

namespace Halfspace.Noise
open Filter Topology

theorem end_projections : EndProjections := fun est q => by
  refine ⟨fun {n} s v hv => ?_, fun {n} s v w hv hw hvw => ?_⟩
  · have h0 (m : ℕ) : s.proj q (fun _ => 0) m = 0 := by simp [EndSeq.proj]
    have k := Cross.proj_core est s q v (fun _ => 0) hv.1 hv.2 (by simp) (by simp)
      (by simp) (by simp [h0])
    simpa only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] using k
  · have hw4 : ∀ᶠ m in atTop, dot (w m) (w m) ≤ 4 := hw.1.eventually (ge_mem_nhds (by norm_num))
    obtain ⟨C, _, hP⟩ := Cross.proj_bound est s q
    refine Cross.proj_core est s q v w hv.1 hv.2 hw.2 hvw hw4 (Cross.bdd_zero (C := C ^ 2)
      ((hP w hw4).mono fun m hm => ?_) (by simpa using hw.1.sub_const 1))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hm 2

end Halfspace.Noise
