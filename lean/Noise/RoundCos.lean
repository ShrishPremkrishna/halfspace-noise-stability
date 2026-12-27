import Noise.RoundLat

/-! Cosine tests on a slice, adapted from Half.SliceCos and Half.Slices. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory Finset

variable {n : ℕ → ℕ}

/-- The slices see `cos (b.x + c)` as the whole cube does. All bounds are uniform. -/
theorem WeakLat.cos_slice (L : WeakLat n) (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ m in atTop, ∀ (b : Fin (n m) → ℝ) (c : ℝ) (j : ℤ),
    dot b b ≤ C → |dot b (L.kr m)| ≤ δ * √(L.N m) → |(j : ℝ)| ≤ δ * √(L.N m) → j % 2 = ((L.p : ℕ) : ℤ) →
    |√(L.N m) * Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) - k0 * Ex (fun x => cos (lin b x + c))| ≤ ε := by
  obtain ⟨S0, hS0⟩ := L.tail (c := 1 / 4) (by norm_num) (ε / (4 * exp (C / 2))) (by positivity)
  set S : ℝ := max S0 (max (8 / ε) 1) with hS
  have hS1 : 1 ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have hS2 : 8 / ε ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have hS3 : S0 ≤ S := le_max_left _ _
  have hSp : 0 < S := by linarith
  set e2 : ℝ := ε / (4 * S) with he2
  have he2p : 0 < e2 := by positivity
  obtain ⟨μ, hμ, hprod⟩ := cos_prod_unif (max C (S ^ 2)) (half_pos he2p)
  refine ⟨min (μ / S) (e2 / 2 / S), by positivity, ?_⟩
  filter_upwards [hS0, L.N_pos, L.entry_small (μ / S) (by positivity), L.sqrtN_top.eventually_gt_atTop S] with m h1 hN h3 h4
  intro b c j hb hbk hj hjp
  have hs := sqrt_pos.2 hN
  have hss := mul_self_sqrt hN.le
  set s := √(L.N m) with hsd
  set F := slF (L.kr m) b c j with hF
  have hFc : Continuous F := slF_cont _ _ _ _
  set P := cos c * ∏ i, cos (b i) with hP
  have hP1 : |P| ≤ 1 := by
    rw [hP, abs_mul, abs_prod]
    exact mul_le_one_of (abs_cos_le_one _) (prod_nonneg fun i _ => abs_nonneg _)
      (prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _)
  set G : ℝ → ℝ := fun u => exp (-(L.N m / 2) * u ^ 2) with hG
  have hGc : Continuous G := by fun_prop
  have hGi : Integrable G := integrable_exp_neg_mul_sq (by positivity)
  set a := S / s with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ π / 2 := by rw [ha, div_le_iff₀ hs]; nlinarith [pi_gt_three]
  -- near zero
  have near : ∀ u, |u| ≤ a → |F u - G u * P| ≤ e2 := fun u hu => by
    have hus : |u| * s ≤ S := by rwa [ha, le_div_iff₀ hs] at hu
    have q1 := hprod (n m) (fun i => u * L.kr m i) b ?_ (hb.trans (le_max_left _ _)) ?_ ?_
    · have e1 : dot (fun i => u * L.kr m i) (fun i => u * L.kr m i) = u ^ 2 * L.N m := by
        rw [dot_self_eq, WeakLat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e1, show -(u ^ 2 * L.N m) / 2 = -(L.N m / 2) * u ^ 2 by ring] at q1
      have q2 : |cos (c - j * u) - cos c| ≤ e2 / 2 := by
        refine (abs_cos_sub_cos_le _ _).trans ?_
        rw [show c - j * u - c = -(j * u) by ring, abs_neg, abs_mul]
        have : |(j : ℝ)| ≤ e2 / 2 / S * s := hj.trans (by gcongr; exact min_le_right _ _)
        calc _ ≤ e2 / 2 / S * s * |u| := by gcongr
          _ = e2 / 2 / S * (|u| * s) := by ring
          _ ≤ e2 / 2 / S * S := by gcongr
          _ = _ := by field_simp
      have e3 : F u - G u * P = cos (c - j * u) * (∏ i, cos (u * L.kr m i + b i) - G u * ∏ i, cos (b i))
          + (cos (c - j * u) - cos c) * (G u * ∏ i, cos (b i)) := by rw [hF, slF_eq, hP]; ring
      have q3 : |G u * ∏ i, cos (b i)| ≤ 1 := by
        rw [abs_mul, abs_prod, abs_of_pos (exp_pos _)]
        refine mul_le_one_of (exp_le_one_iff.2 ?_) (prod_nonneg fun i _ => abs_nonneg _)
          (prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => abs_cos_le_one _)
        have : 0 ≤ L.N m / 2 * u ^ 2 := by positivity
        linarith
      rw [e3]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      calc _ ≤ 1 * (e2 / 2) + e2 / 2 * 1 := by
            gcongr
            exact abs_cos_le_one _
        _ = _ := by ring
    · refine le_trans ?_ (le_max_right _ _)
      rw [dot_self_eq]
      calc ∑ i, (u * L.kr m i) ^ 2 = (|u| * s) ^ 2 := by
            rw [mul_pow, sq_abs, hsd, sq_sqrt hN.le, WeakLat.N, mul_sum]; exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := by gcongr
    · intro i
      rw [abs_mul]
      calc _ ≤ |u| * (μ / S * s) := by gcongr; exact h3 i
        _ = μ / S * (|u| * s) := by ring
        _ ≤ μ / S * S := by gcongr
        _ = _ := by field_simp
    · have e1 : dot (fun i => u * L.kr m i) b = u * dot b (L.kr m) := by
        simp only [dot, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have : |dot b (L.kr m)| ≤ μ / S * s := hbk.trans (by gcongr; exact min_le_left _ _)
      rw [e1, abs_mul]
      calc _ ≤ |u| * (μ / S * s) := by gcongr
        _ = μ / S * (|u| * s) := by ring
        _ ≤ μ / S * S := by gcongr
        _ = _ := by field_simp
  have hpar : (∑ i, L.k m i) % 2 = j % 2 := by
    have := L.par m
    have : ((L.p : ℕ) : ℤ) % 2 = ((L.p : ℕ) : ℤ) := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast L.p.2)
    omega
  have hform : Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) = (1 / π) * ∫ u in (0)..(π / 2), (F u + F (-u)) :=
    slice_eq (L.k m) b c j hpar
  have hΦ : Continuous fun u => F u + F (-u) := by fun_prop
  have hΨ : Continuous fun u => 2 * (G u * P) := by fun_prop
  -- the three pieces
  have I1 : |∫ u in (0)..a, ((F u + F (-u)) - 2 * (G u * P))| ≤ 2 * e2 * a := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := 2 * e2)
      (f := fun u => (F u + F (-u)) - 2 * (G u * P)) fun u hu => by
        rw [Set.uIoc_of_le ha0.le] at hu
        have hu1 : |u| ≤ a := by rw [abs_of_pos hu.1]; exact hu.2
        have n1 := near u hu1
        have n2 := near (-u) (by rwa [abs_neg])
        have hGn : G (-u) = G u := by simp [hG]
        rw [hGn] at n2
        rw [norm_eq_abs, show F u + F (-u) - 2 * (G u * P) = (F u - G u * P) + (F (-u) - G u * P) by ring]
        exact (abs_add_le _ _).trans (by linarith)
    rwa [sub_zero, abs_of_pos ha0] at this
  have I2 : |∫ u in a..(π / 2), (F u + F (-u))| ≤ 2 * exp (C / 2) * (ε / (4 * exp (C / 2)) / s) := by
    have hpt : ∀ u, |F u + F (-u)| ≤ 2 * exp (C / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) := fun u => by
      have a1 := slF_le (L.kr m) b c j u
      have a2 := slF_le (L.kr m) b c j (-u)
      rw [D_neg] at a2
      have a3 : exp (dot b b / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) ≤ exp (C / 2) * exp (-(1 / 4) * D (L.kr m) u ^ 2) := by gcongr
      exact (abs_add_le _ _).trans (by linarith)
    have hEc := exp_D_cont (L.kr m) (1 / 4)
    refine (intervalIntegral.abs_integral_le_integral_abs ha1).trans ?_
    refine (intervalIntegral.integral_mono_on ha1 (hΦ.abs.intervalIntegrable _ _) ((hEc.const_mul _).intervalIntegrable _ _)
      fun u _ => hpt u).trans ?_
    rw [intervalIntegral.integral_const_mul]
    gcongr
    rw [le_div_iff₀ hs, mul_comm]
    refine le_trans ?_ h1
    gcongr
    rw [intervalIntegral.integral_of_le ha1]
    refine setIntegral_mono_set ?_ (Eventually.of_forall fun u => (exp_pos _).le) (Eventually.of_forall fun u hu => ?_)
    · exact hEc.integrableOn_Icc.mono_set fun u hu => hu.1
    · have hu0 : 0 < u := ha0.trans hu.1
      refine ⟨⟨hu0.le, by linarith [hu.2, pi_pos]⟩, ?_⟩
      rw [min_eq_left (by linarith [hu.2])]
      have := hu.1
      rw [ha, div_lt_iff₀ hs] at this
      exact hS3.trans this.le
  have I3 : |∫ u in Set.Ioi a, 2 * (G u * P)| ≤ 2 * (2 / S / s) := by
    rw [integral_const_mul, integral_mul_const, abs_mul, abs_mul, abs_two]
    have h5 := gauss_tail hN hSp
    have h6 : 0 ≤ ∫ u in Set.Ioi a, G u := integral_nonneg fun u => (exp_pos _).le
    rw [abs_of_nonneg h6]
    calc _ ≤ 2 * ((2 / S / s) * 1) := by
          gcongr
          rw [le_div_iff₀ hs, mul_comm]; exact h5
      _ = _ := by ring
  have e4 : k0 * Ex (fun x => cos (lin b x + c)) = s / π * ∫ u in Set.Ioi 0, 2 * (G u * P) := by
    rw [Ex_cos, gauss_half hN, integral_const_mul, integral_mul_const]; ring
  have hi : ∀ t : Set ℝ, IntegrableOn (fun u => 2 * (G u * P)) t := fun t => ((hGi.mul_const P).const_mul 2).integrableOn
  have e5 : ∫ u in Set.Ioi 0, 2 * (G u * P) = (∫ u in (0)..a, 2 * (G u * P)) + ∫ u in Set.Ioi a, 2 * (G u * P) := by
    rw [intervalIntegral.integral_of_le ha0.le, ← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hi _) (hi _),
      Set.Ioc_union_Ioi_eq_Ioi ha0.le]
  have e6 : s * Ex (fun x => cos (lin b x + c) * (if lin (L.kr m) x = j then 1 else 0)) - k0 * Ex (fun x => cos (lin b x + c))
      = s / π * ((∫ u in (0)..a, ((F u + F (-u)) - 2 * (G u * P))) + (∫ u in a..(π / 2), (F u + F (-u))) - ∫ u in Set.Ioi a, 2 * (G u * P)) := by
    rw [hform, e4, e5, intervalIntegral.integral_sub (hΦ.intervalIntegrable _ _) (hΨ.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hΦ.intervalIntegrable 0 a) (hΦ.intervalIntegrable a (π / 2))]
    ring
  rw [e6, abs_mul, abs_of_pos (by positivity : 0 < s / π)]
  have hS4 : 2 / S ≤ ε / 4 := by
    rw [div_le_iff₀ hε] at hS2
    rw [div_le_iff₀ hSp]; linarith
  calc _ ≤ s / π * (2 * e2 * a + 2 * exp (C / 2) * (ε / (4 * exp (C / 2)) / s) + 2 * (2 / S / s)) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add I1 I2)) I3)
    _ = (ε + 2 * (2 / S)) / π := by rw [he2, ha]; field_simp; ring
    _ ≤ (ε + 2 * (ε / 4)) / 3 := by gcongr; exact pi_gt_three.le
    _ ≤ ε := by linarith

/-- `WeakLat.cos_slice` with the signs on `A` fixed. -/
theorem WeakLat.cos_slice_on (L : WeakLat n) (C : ℝ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ m in atTop,
    ∀ (b : Fin (n m) → ℝ) (c : ℝ) (j : ℤ) (A : Finset (Fin (n m))) (q : Cube (n m)),
    dot b b ≤ C → |dot b (L.kr m)| ≤ δ * √(L.N m) → |(j : ℝ)| ≤ δ * √(L.N m) → j % 2 = ((L.p : ℕ) : ℤ) → A.card ≤ M →
    |√(L.N m) * Ex (fun x => cos (lin b x + c) * fixA A q x * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => cos (lin b x + c) * fixA A q x)| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := L.cos_slice (2 * C + 5 * M) hε
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [h, L.entry_small (δ / 2 / (2 * (M + 1))) (by positivity)] with m h1 h2 b c j A q hb hbk hj hjp hA
  have hs := sqrt_nonneg (L.N m)
  have e1 := cos_fix A q b c fun x => if lin (L.kr m) x = j then 1 else 0
  have e2 := cos_fix A q b c fun _ => 1
  simp only [mul_one] at e2
  rw [e1, e2, mul_div_assoc', mul_div_assoc', ← sub_div, mul_sum, mul_sum, ← sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ A.card), div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ T ∈ A.powerset, |√(L.N m) * ((∏ i ∈ T, sg (q i)) * Ex fun x => cos (lin (addT b T) x + (c - T.card * (π / 2))) * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * ((∏ i ∈ T, sg (q i)) * Ex fun x => cos (lin (addT b T) x + (c - T.card * (π / 2))))| ≤ ε := fun T hT => by
    have hTc : (T.card : ℝ) ≤ M := by exact_mod_cast (card_le_card (mem_powerset.1 hT)).trans hA
    rw [mul_left_comm, mul_left_comm k0, ← mul_sub, abs_mul, abs_prod]
    simp only [abs_sg, prod_const_one, one_mul]
    refine h1 _ _ j ((dot_addT b T).trans (by gcongr)) ((dot_addT_k b _ T h2).trans ?_) (hj.trans (by gcongr; linarith)) hjp
    have : 2 * (T.card : ℝ) * (δ / 2 / (2 * (M + 1)) * √(L.N m)) ≤ δ / 2 * √(L.N m) := by
      calc _ ≤ 2 * ((M : ℝ) + 1) * (δ / 2 / (2 * (M + 1)) * √(L.N m)) := by gcongr; linarith
        _ = _ := by field_simp
    linarith
  refine (sum_le_sum this).trans (le_of_eq ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

end Halfspace.Noise.Round
