import Half.TieTools

/-! The lattice hypotheses needed by the slice rule. A period estimate replaces the global fourth moment. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory Finset

/-- A sequence of integer vectors `k m : Fin (n m) → ℤ` with one resonance: `D (k m) u` is bounded only near the multiples of `π`. -/
structure WeakLat (n : ℕ → ℕ) where
  /-- the vectors -/
  k : ∀ m, Fin (n m) → ℤ
  /-- the parity of the sum -/
  p : Fin 2
  par : ∀ m, (∑ i, k m i) % 2 = ((p : ℕ) : ℤ)
  top : Tendsto (fun m => ∑ i, (k m i : ℝ) ^ 2) atTop atTop
  small : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |(k m i : ℝ)| ≤ ε * √(∑ j, (k m j : ℝ) ^ 2)
  period : ∀ c : ℝ, 0 < c → ∃ K : ℝ, ∀ᶠ m in atTop,
    √(∑ j, (k m j : ℝ) ^ 2) * (∫ u in (0)..π, exp (-c * D (fun i => (k m i : ℝ)) u ^ 2)) ≤ K
  sep : ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ m in atTop, ∀ u ∈ Set.Icc 0 π,
    D (fun i => (k m i : ℝ)) u ≤ R → min u (π - u) * √(∑ i, (k m i : ℝ) ^ 2) ≤ C

variable {n : ℕ → ℕ}

/-- The vectors with real entries. -/
def WeakLat.kr (L : WeakLat n) (m : ℕ) : Fin (n m) → ℝ := fun i => (L.k m i : ℝ)

/-- The sum of the squares. -/
def WeakLat.N (L : WeakLat n) (m : ℕ) : ℝ := ∑ i, L.kr m i ^ 2

theorem WeakLat.N_eq {n : ℕ → ℕ} (L : WeakLat n) (m : ℕ) : L.N m = dot (L.kr m) (L.kr m) := (dot_self_eq _).symm

theorem WeakLat.N_top {n : ℕ → ℕ} (L : WeakLat n) : Filter.Tendsto L.N Filter.atTop Filter.atTop := L.top

theorem WeakLat.N_nonneg {n : ℕ → ℕ} (L : WeakLat n) (m : ℕ) : 0 ≤ L.N m := sum_nonneg fun _ _ => sq_nonneg _

lemma WeakLat.N_pos (L : WeakLat n) : ∀ᶠ m in atTop, 0 < L.N m := L.N_top.eventually_gt_atTop 0

lemma WeakLat.sqrtN_top (L : WeakLat n) : Tendsto (fun m => √(L.N m)) atTop atTop := tendsto_sqrt_atTop.comp L.N_top

lemma WeakLat.entry_small (L : WeakLat n) : ∀ ε > 0, ∀ᶠ m in atTop, ∀ i, |L.kr m i| ≤ ε * √(L.N m) := L.small

lemma WeakLat.period_le (L : WeakLat n) {c : ℝ} (hc : 0 < c) : ∃ K : ℝ, ∀ᶠ m in atTop,
    √(L.N m) * (∫ u in (0)..π, exp (-c * D (L.kr m) u ^ 2)) ≤ K := L.period c hc

def WeakLat.comp (L : WeakLat n) (φ : ℕ → ℕ) (hφ : StrictMono φ) : WeakLat (fun m => n (φ m)) where
  k m := L.k (φ m)
  p := L.p
  par m := L.par (φ m)
  top := L.top.comp hφ.tendsto_atTop
  small ε hε := hφ.tendsto_atTop.eventually (L.small ε hε)
  period c hc := (L.period c hc).imp fun _ h => hφ.tendsto_atTop.eventually h
  sep R := (L.sep R).imp fun _ h => hφ.tendsto_atTop.eventually h

theorem WeakLat.tail (L : WeakLat n) {c : ℝ} (hc : 0 < c) : ∀ ε > 0, ∃ C, ∀ᶠ m in atTop,
    √(L.N m) * ∫ u in {u | u ∈ Set.Icc 0 π ∧ C ≤ min u (π - u) * √(L.N m)}, exp (-c * D (L.kr m) u ^ 2) ≤ ε := by
  intro ε hε
  obtain ⟨K, hK⟩ := L.period_le (half_pos hc)
  obtain ⟨R, hR, hR'⟩ := exists_R (K := K) hc hε
  obtain ⟨C, hC⟩ := L.sep R
  refine ⟨C + 1, ?_⟩
  filter_upwards [hC, hK] with m h1 h2
  set T := {u | u ∈ Set.Icc 0 π ∧ C + 1 ≤ min u (π - u) * √(L.N m)} with hT
  have hTs : T ⊆ Set.Icc 0 π := fun u hu => hu.1
  have hTm : MeasurableSet T := measurableSet_Icc.inter
    (measurableSet_le measurable_const ((measurable_id.min (measurable_const.sub measurable_id)).mul_const _))
  have hi : IntegrableOn (fun u => exp (-(c / 2) * R ^ 2) * exp (-(c / 2) * D (L.kr m) u ^ 2)) (Set.Icc 0 π) :=
    ((exp_D_cont (L.kr m) (c / 2)).const_mul _).integrableOn_Icc
  have hle : ∫ u in T, exp (-c * D (L.kr m) u ^ 2)
      ≤ exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2) := by
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le pi_pos.le, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_mono_on ((exp_D_cont (L.kr m) c).integrableOn_Icc.mono_set hTs)
      (hi.mono_set hTs) hTm fun u hu => exp_split hc hR ?_).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun u => by positivity) (Eventually.of_forall hTs))
    by_contra h
    have := h1 u hu.1 (not_le.1 h).le
    have h3 : C + 1 ≤ min u (π - u) * √(L.N m) := hu.2
    have h4 : min u (π - u) * √(L.N m) ≤ C := this
    linarith
  calc _ ≤ √(L.N m) * (exp (-(c / 2) * R ^ 2) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) := by gcongr
    _ = exp (-(c / 2) * R ^ 2) * (√(L.N m) * ∫ u in (0)..π, exp (-(c / 2) * D (L.kr m) u ^ 2)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans hR'

theorem WeakLat.slice_moment (L : WeakLat n) : ∃ C, ∀ᶠ m in atTop, ∀ (v : Fin (n m) → ℝ) (j : ℤ),
    dot v v ≤ 1 → √(L.N m) * Ex (fun x => exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0)) ≤ C := by
  obtain ⟨K, hK⟩ := L.period_le (c := 2 / π ^ 2) (by positivity)
  refine ⟨2 * (exp (3 / 2) * K), ?_⟩
  filter_upwards [hK] with m h v j hv
  have h1 := moment_one v (L.k m) hv j
  have h2 := moment_one (-v) (L.k m) (by simpa [dot] using hv) j
  have h3 : Ex (fun x => exp |lin v x| * (if lin (L.kr m) x = j then 1 else 0))
      ≤ 2 * (exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2)) := by
    refine le_trans ?_ ((add_le_add h1 h2).trans (le_of_eq (two_mul _).symm))
    rw [← Ex_add]
    refine Ex_mono fun x => ?_
    have e : lin (-v) x = -lin v x := by simp [lin]
    rw [← add_mul, e]
    change _ ≤ (exp (lin v x) + exp (-lin v x)) * (if lin (L.kr m) x = j then 1 else 0)
    refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
    rcases abs_choice (lin v x) with h | h <;> rw [h] <;> linarith [exp_pos (lin v x), exp_pos (-lin v x)]
  calc _ ≤ √(L.N m) * (2 * (exp (3 / 2) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2))) := by gcongr
    _ = 2 * (exp (3 / 2) * (√(L.N m) * ∫ u in (0)..π, exp (-(2 / π ^ 2) * D (L.kr m) u ^ 2))) := by ring
    _ ≤ _ := by gcongr

end Halfspace.Noise.Round
