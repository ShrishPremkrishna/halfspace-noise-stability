import Noise.RoundSpec
import Half.Finish

/-! Stability of the local lattice under a bounded number of coordinate changes. -/
namespace Halfspace.Noise.Round
open Real Filter Topology Finset MeasureTheory
variable {n : ℕ → ℕ}

theorem changed_N (L : WeakLat n) (k' : ∀ m, Fin (n m) → ℤ) (M : ℕ) (hc : ∀ m, #{i | k' m i ≠ L.k m i} ≤ M)
    (hb : ∀ m i, |k' m i| ≤ |L.k m i| + M) :
    ∀ ε > 0, ∀ᶠ m in atTop, |∑ i, (k' m i : ℝ) ^ 2 - L.N m| ≤ ε * L.N m := by
  intro ε hε
  have h0 : 0 < √(ε / (5 * (M + 1))) := sqrt_pos.2 (by positivity)
  filter_upwards [L.entry_small _ h0, L.N_top.eventually_ge_atTop (M ^ 2 / (ε / (5 * (M + 1))))] with m h1 h2
  set e := ε / (5 * (M + 1)) with he
  have e0 : 0 < e := by positivity
  have N0 := L.N_nonneg m
  have h3 : (M : ℝ) ≤ √e * √(L.N m) := by
    rw [← sqrt_mul e0.le]; refine le_sqrt_of_sq_le ?_
    rw [div_le_iff₀ e0] at h2; linarith
  have h6 : (√e * √(L.N m)) ^ 2 = e * L.N m := by rw [mul_pow, sq_sqrt e0.le, sq_sqrt N0]
  have := sum_changed (L.k m) (k' m) M (hc m) (fun z => (z : ℝ) ^ 2) (b := 5 * (e * L.N m)) (by positivity) fun i _ => by
    have h4 : |(k' m i : ℝ)| ≤ |(L.k m i : ℝ)| + M := by exact_mod_cast hb m i
    have h5 : |(L.k m i : ℝ)| ≤ √e * √(L.N m) := h1 i
    have h7 : (k' m i : ℝ) ^ 2 ≤ 4 * (e * L.N m) := by
      rw [← sq_abs, ← h6]
      calc _ ≤ (2 * (√e * √(L.N m))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
        _ = _ := by ring
    have h8 : (L.k m i : ℝ) ^ 2 ≤ e * L.N m := by rw [← sq_abs, ← h6]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (k' m i : ℝ), sq_nonneg (L.k m i : ℝ)]
  refine this.trans ?_
  have h9 : (M : ℝ) * (5 * e) ≤ ε := by
    rw [he, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  calc _ = (M : ℝ) * (5 * e) * L.N m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h9 N0

lemma changed_D {N : ℕ} (k k' : Fin N → ℤ) (M : ℕ) (hc : #{i | k' i ≠ k i} ≤ M) (u : ℝ) :
    D (fun i => (k i : ℝ)) u ^ 2 ≤ D (fun i => (k' i : ℝ)) u ^ 2 + M * (π / 2) ^ 2 := by
  rw [D_sq_eq, D_sq_eq]
  have h := sum_changed k' k M (by simpa only [ne_comm] using hc) (fun z => dpi (u * z) ^ 2)
    (b := (π / 2) ^ 2) (by positivity) fun i _ => by
      have a1 := pow_le_pow_left₀ (dpi_nonneg _) (dpi_le (u * k i)) 2
      have a2 := pow_le_pow_left₀ (dpi_nonneg _) (dpi_le (u * k' i)) 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (dpi (u * k i)), sq_nonneg (dpi (u * k' i))]
  exact sub_le_iff_le_add'.mp (abs_le.mp h).2

theorem WeakLat.modify (L : WeakLat n) (k' : ∀ m, Fin (n m) → ℤ) (p' : Fin 2) (M : ℕ)
    (hc : ∀ m, #{i | k' m i ≠ L.k m i} ≤ M) (hb : ∀ m i, |k' m i| ≤ |L.k m i| + M)
    (hp : ∀ m, (∑ i, k' m i) % 2 = ((p' : ℕ) : ℤ)) :
    ∃ L' : WeakLat n, L'.k = k' ∧ L'.p = p' ∧ Tendsto (fun m => L'.N m / L.N m) atTop (nhds 1) := by
  have hN := changed_N L k' M hc hb
  let a := fun m i => (k' m i : ℝ)
  let N := fun m => ∑ i, a m i ^ 2
  have hn : ∀ᶠ m in atTop, √(N m) ≤ 2 * √(L.N m) ∧ √(L.N m) ≤ 2 * √(N m) := by
    filter_upwards [hN (1/2) (by norm_num)] with m hm
    have h0 := L.N_nonneg m
    have h1 : 0 ≤ N m := sum_nonneg fun _ _ => sq_nonneg _
    change |N m - L.N m| ≤ _ at hm
    constructor <;> rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by assumption)] <;>
      linarith [(abs_le.mp hm).1, (abs_le.mp hm).2]
  refine ⟨⟨k', p', hp, ?_, ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (L.N_top.atTop_mul_const (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hN (1 / 2) (by norm_num)] with m hm
    linarith [(abs_le.1 hm).1]
  · intro ε hε
    filter_upwards [hn, L.entry_small (ε/4) (by positivity),
      L.sqrtN_top.eventually_ge_atTop (4*M/ε)] with m hm he ht i
    have h : |(k' m i : ℝ)| ≤ |L.kr m i| + M := by unfold WeakLat.kr; exact_mod_cast hb m i
    rw [div_le_iff₀ hε] at ht
    change _ ≤ ε * √(N m)
    linarith [he i, mul_le_mul_of_nonneg_left hm.2 hε.le]
  · intro c hc'
    obtain ⟨K,hK⟩ := L.period_le hc'
    let b := exp (c * (M * (π / 2)^2))
    have b0 : 0 < b := exp_pos _
    refine ⟨2 * b * K, ?_⟩
    filter_upwards [hn,hK] with m hm hk
    have he : ∀ u ∈ Set.Icc 0 π, exp (-c * D (a m) u ^ 2) ≤ b * exp (-c * D (L.kr m) u ^ 2) := by
      intro u _
      unfold b
      rw [← exp_add, exp_le_exp]
      have hd : D (L.kr m) u ^ 2 ≤ D (a m) u ^ 2 + M * (π / 2)^2 :=
        changed_D _ _ M (hc m) u
      linarith [mul_le_mul_of_nonneg_left hd hc'.le]
    have hi := intervalIntegral.integral_mono_on (μ := volume) pi_pos.le
      ((exp_D_cont (a m) c).intervalIntegrable _ _)
      (((exp_D_cont (L.kr m) c).const_mul b).intervalIntegrable _ _) he
    rw [intervalIntegral.integral_const_mul] at hi
    have h0 : 0 ≤ ∫ u in (0)..π, exp (-c * D (a m) u ^ 2) :=
      intervalIntegral.integral_nonneg pi_pos.le (fun _ _ => (exp_pos _).le)
    refine (mul_le_mul hm.1 hi h0 (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk (show 0 ≤ 2*b by positivity))
    exact le_of_eq (by ring)
  · intro R
    obtain ⟨C, hC⟩ := L.sep (√(R ^ 2 + M * (π / 2) ^ 2))
    refine ⟨2 * C, ?_⟩
    filter_upwards [hC, hN 3 (by norm_num)] with m h1 h2 u hu hD
    have h3 : D (fun i => (L.k m i : ℝ)) u ≤ √(R ^ 2 + M * (π / 2) ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have h4 := pow_le_pow_left₀ (zero_le_D _ _) hD 2
      exact (changed_D _ _ M (hc m) u).trans (add_le_add h4 le_rfl)
    have h6 := h1 u hu h3
    have h7 : √(∑ i, (k' m i : ℝ) ^ 2) ≤ 2 * √(L.N m) := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)], ← sqrt_mul (by norm_num)]
      exact sqrt_le_sqrt (by linarith [(abs_le.1 h2).2])
    have h8 : 0 ≤ min u (π - u) := le_min hu.1 (by linarith [hu.2])
    calc _ ≤ min u (π - u) * (2 * √(L.N m)) := mul_le_mul_of_nonneg_left h7 h8
      _ = 2 * (min u (π - u) * √(L.N m)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by norm_num)
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hN (ε / 2) (by positivity), L.N_top.eventually_ge_atTop 1] with m h1 h2
    have N0 : 0 < L.N m := by linarith
    have e : (∑ i, (k' m i : ℝ) ^ 2) / L.N m - 1 = (∑ i, (k' m i : ℝ) ^ 2 - L.N m) / L.N m := by field_simp
    change dist ((∑ i, (k' m i : ℝ) ^ 2) / L.N m) 1 < ε
    rw [dist_eq, e, abs_div, abs_of_pos N0, div_lt_iff₀ N0]
    exact lt_of_le_of_lt h1 (by nlinarith)

end Halfspace.Noise.Round
