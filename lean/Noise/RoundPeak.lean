import Noise.RoundData

/-! Minimize the distance near a separating time, pass to a fixed parity, and construct the lattice. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology

variable {n : ℕ → ℕ} {s : EndSeq n}

theorem Peak.extract (P : Peak s) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (Data (s.comp φ hφ)) := by
  let t := P.t
  let R := P.R
  have h1 : ∀ m, D (s.a m) (t m) ≤ R := P.dist
  have hs : Sep s t := P.sep
  have R0 : 0 ≤ R := (zero_le_D _ _).trans (h1 0)
  have p0 := pi_pos
  have good : ∀ᶠ m in atTop, ∃ t0 : ℝ, |t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧
      dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0 := by
    let z : Seq n := ⟨s.a, s.h, s.unit, s.h_pos, s.le, s.h_zero⟩
    filter_upwards [z.top (2 * R + 1), P.top.eventually_ge_atTop (2 * R + 2)]
      with m hm ht
    have ht' : 2 * R + 2 ≤ t m := ht
    obtain ⟨t0, g1, g2, g3⟩ := exists_min (s.a m) (s.unit m) (s.le m) (s.h_pos m) (h1 m) hm
    obtain ⟨g4, g5⟩ := abs_le.1 g1
    exact ⟨t0, g1, g2, by linarith, g3⟩
  have par : ∃ p : Fin 2, ∃ᶠ m in atTop, ∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧
      dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
      (∑ i, round (t0 * s.a m i / π)) % 2 = ((p : ℕ) : ℤ) := by
    have h : ∃ᶠ m in atTop, _ := good.frequently
    have h' := h.mono (q := fun m => (∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧
        dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
        (∑ i, round (t0 * s.a m i / π)) % 2 = (((0 : Fin 2) : ℕ) : ℤ)) ∨ (∃ t0 : ℝ, (|t0 - t m| ≤ 2 * R + 1 ∧ D (s.a m) t0 ≤ R ∧ 1 ≤ t0 ∧
        dot (fun i => t0 * s.a m i - π * round (t0 * s.a m i / π)) (s.a m) = 0) ∧
        (∑ i, round (t0 * s.a m i / π)) % 2 = (((1 : Fin 2) : ℕ) : ℤ))) (by
      rintro m ⟨t0, g⟩
      rcases Int.emod_two_eq_zero_or_one (∑ i, round (t0 * s.a m i / π)) with e | e
      · exact Or.inl ⟨t0, g, by simpa using e⟩
      · exact Or.inr ⟨t0, g, by simpa using e⟩)
    rcases frequently_or_distrib.1 h' with g | g
    · exact ⟨0, g⟩
    · exact ⟨1, g⟩
  obtain ⟨p, hp⟩ := par
  obtain ⟨φ, hφ, h4⟩ := extraction_of_frequently_atTop hp
  choose t0 g gp using h4
  let k : ∀ m, Fin (n (φ m)) → ℤ := fun m i => round (t0 m * s.a (φ m) i / π)
  let kr : ∀ m, Fin (n (φ m)) → ℝ := fun m i => (round (t0 m * s.a (φ m) i / π) : ℝ)
  let w : ∀ m, Fin (n (φ m)) → ℝ := fun m => (t0 m / π) • s.a (φ m) - kr m
  have F := fun m => round_facts (s.a (φ m)) (s.unit (φ m)) (g m).2.2.1 (g m).2.1
    le_rfl (g m).2.2.2 (kr m) rfl (w m) rfl
  have eN : ∀ m, ∑ i, (k m i : ℝ) ^ 2 = dot (kr m) (kr m) := fun m => (dot_self_eq _).symm
  have ttop : Tendsto t0 atTop atTop := by
    rw [tendsto_atTop]
    intro c
    filter_upwards [hφ.tendsto_atTop.eventually (P.top.eventually_ge_atTop (c + (2 * R + 1)))] with m hm
    have : c + (2 * R + 1) ≤ t (φ m) := hm
    linarith [(abs_le.1 (g m).1).1]
  have top' : Tendsto (fun m => ∑ i, (k m i : ℝ) ^ 2) atTop atTop := by
    have h5 : Tendsto (fun m => (t0 m / π) ^ 2) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp (ttop.atTop_div_const p0)
    exact tendsto_atTop_mono (fun m => by rw [eN]; exact (F m).2.2.2.2.2.1) h5
  have sep' : ∀ R1 : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u ∈ Set.Icc 0 π,
      D (kr m) u ≤ R1 → min u (π - u) * √(∑ i, (k m i : ℝ) ^ 2) ≤ C := by
    intro R1
    obtain ⟨C, hC⟩ := hs (R1 + π * R)
    refine ⟨(|C| + (2 * R + 1)) * (1 + π * R), ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually hC] with m hm u hu hD
    obtain ⟨f1, -, -, -, -, -, f7, -⟩ := F m
    obtain ⟨c1, -, c3, -⟩ := g m
    obtain ⟨c4, c5⟩ := abs_le.1 c1
    have T0 : 0 < t0 m := by linarith
    set v := u * (t0 m / π) with hv
    have v0 : 0 ≤ v := mul_nonneg hu.1 (by positivity)
    have d1 : D (s.a (φ m)) v ≤ R1 + π * R := by
      have e : (t0 m / π) • s.a (φ m) = kr m + w m := by simp only [w]; abel
      rw [hv, ← D_smul, e]
      refine (D_add_vec _ _ _).trans (add_le_add hD ?_)
      rw [abs_of_nonneg hu.1]
      exact mul_le_mul hu.2 (sqrt_le_iff.2 ⟨R0, f1⟩) (sqrt_nonneg _) p0.le
    have d2 : min v (t0 m - v) ≤ |C| + (2 * R + 1) := by
      by_cases h5 : v ≤ t (φ m)
      · rcases hm v v0 h5 d1 with h6 | h6
        · exact (min_le_left _ _).trans (by linarith [le_abs_self C])
        · exact (min_le_right _ _).trans (by linarith [le_abs_self C])
      · exact (min_le_right _ _).trans (by push Not at h5; linarith [abs_nonneg C])
    have e1 : min u (π - u) = min v (t0 m - v) * (π / t0 m) := by
      rw [min_mul_of_nonneg _ _ (by positivity), hv]; congr 1 <;> field_simp
    have e2 : √(∑ i, (k m i : ℝ) ^ 2) ≤ t0 m / π + R := by
      rw [eN]; refine sqrt_le_iff.2 ⟨by positivity, f7.trans ?_⟩
      have : 0 ≤ t0 m / π * R := by positivity
      nlinarith
    have m0 : 0 ≤ min u (π - u) := le_min hu.1 (by linarith [hu.2])
    calc _ ≤ min u (π - u) * (t0 m / π + R) := mul_le_mul_of_nonneg_left e2 m0
      _ = min v (t0 m - v) * (1 + π * R / t0 m) := by rw [e1]; field_simp
      _ ≤ (|C| + (2 * R + 1)) * (1 + π * R) := by
          refine mul_le_mul d2 ?_ (by positivity) (by positivity)
          have : π * R / t0 m ≤ π * R := div_le_self (by positivity) c3
          linarith
  let ρ := fun m => π / t0 m
  have ht0 (m) : 0 < t0 m := by linarith [(g m).2.2.1]
  have hρ (m) : 0 < ρ m := div_pos p0 (ht0 m)
  have hz : Tendsto ρ atTop (𝓝 0) := ttop.const_div_atTop _
  have hτ : 0 < P.τ := by linarith [P.lower]
  have hscale : Tendsto (fun m => s.b (φ m) * t0 m) atTop (𝓝 P.τ) := by
    have hzero : Tendsto (fun m => s.b (φ m) * (t0 m - t (φ m))) atTop (𝓝 0) := by
      have h := ((b_zero s).comp hφ.tendsto_atTop).mul_const (2 * R + 1)
      rw [zero_mul] at h
      refine squeeze_zero_norm (fun m => ?_) h
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (s.b_pos _)]
      exact mul_le_mul_of_nonneg_left (g m).1 (s.b_pos _).le
    have h := (P.lim.comp hφ.tendsto_atTop).add hzero
    rw [add_zero] at h
    exact h.congr fun m => by simp only [Function.comp_apply, t]; ring
  have hroot : Tendsto (fun m => √(dot (kr m) (kr m)) * ρ m) atTop (𝓝 1) := by
    have h := (hz.const_mul R).const_add 1
    rw [mul_zero, add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
    · intro m
      have ht := ht0 m
      calc
        (1 : ℝ) = t0 m / π * ρ m := by unfold ρ; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (F m).2.2.2.2.2.1) (hρ m).le
    · intro m
      have ht := ht0 m
      have hle : √(dot (kr m) (kr m)) ≤ t0 m / π + R := by
        refine sqrt_le_iff.2 ⟨by positivity, (F m).2.2.2.2.2.2.1.trans ?_⟩
        nlinarith [show 0 ≤ t0 m / π * R by positivity]
      calc
        _ ≤ (t0 m / π + R) * ρ m := mul_le_mul_of_nonneg_right hle (hρ m).le
        _ = _ := by unfold ρ; field_simp
  have small : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |kr m i| ≤ ε * √(∑ j, (k m j : ℝ) ^ 2) := by
    intro ε hε
    filter_upwards [hφ.tendsto_atTop.eventually (s.h_zero.eventually_le_const (half_pos hε)),
      hz.eventually_le_const hε] with m hm hm' i
    rw [eN]
    have hi : |kr m i + w m i| ≤ t0 m / π * (ε / 2) := by
      have he : kr m i + w m i = t0 m / π * s.a (φ m) i := by
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have := ht0 m
      rw [he, abs_mul, abs_of_pos (by positivity : 0 < t0 m / π)]
      exact mul_le_mul_of_nonneg_left ((s.le _ _).trans hm) (by positivity)
    have he : 1 ≤ t0 m / π * ε := by
      unfold ρ at hm'
      rw [div_le_iff₀ (ht0 m)] at hm'
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      linarith
    have hle := mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (F m).2.2.2.2.2.1) hε.le
    have ha := abs_sub (kr m i + w m i) (w m i)
    rw [add_sub_cancel_right] at ha
    linarith [(F m).2.1 i]
  have hperiod : ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ᶠ m in atTop,
      √(∑ j, (k m j : ℝ) ^ 2) * (∫ u in (0)..π, exp (-c * D (kr m) u ^ 2)) ≤ K := by
    intro c hc
    let U := (P.τ + 1) / π
    refine ⟨2 * (exp (c * (π * R) ^ 2) * (√(π / (c / 2 / 2)) * (1 + 2 * π * U))), ?_⟩
    filter_upwards [hroot.eventually_le_const (show (1 : ℝ) < 2 by norm_num),
      hscale.eventually_le_const (show P.τ < P.τ + 1 by linarith),
      hφ.tendsto_atTop.eventually (small_bits s)] with m hN hu hm
    rw [eN]
    refine period_band (hρ m) R0 (F m).2.2.2.1 (F m).1 hm ?_ hN hc
    unfold ρ U
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right hu pi_pos.le
  let L : WeakLat (fun m => n (φ m)) := ⟨k, p, gp, top', small, hperiod, sep'⟩
  refine ⟨φ, hφ, ⟨⟨L, w, ρ, R, π / P.τ, R0, div_pos pi_pos hτ, hρ, fun m => (F m).1,
    fun m => (F m).2.1, fun m => (F m).2.2.1, fun m => (F m).2.2.2.1, ?_, ?_⟩⟩⟩
  · refine (tendsto_const_nhds.div hscale hτ.ne').congr fun m => ?_
    change π / (s.b (φ m) * t0 m) = (π / t0 m) / s.b (φ m)
    rw [div_div, mul_comm]
  · exact hroot.congr fun m => by rw [L.N_eq]; rfl

end Halfspace.Noise.Round
