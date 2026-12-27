import Noise.RoundCos

/-! Linear and absolute tests under conditioning, adapted from Half.Slices. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory Finset

variable {n : ℕ → ℕ}

section fixed
variable (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) (j : ℕ → ℤ) (hj : ∀ m, j m % 2 = ((L.p : ℕ) : ℤ))
    (hj' : Tendsto (fun m => (j m : ℝ) / √(L.N m)) atTop (𝓝 0)) (c : ℕ → ℝ) (C : ℝ) (hc : ∀ m, |c m| ≤ C)
    (M : ℕ) (A : ∀ m, Finset (Fin (n m))) (hA : ∀ m, (A m).card ≤ M) (q : ∀ m, Cube (n m))

/-- The difference between the slice and the cube. -/
noncomputable def slT (L : WeakLat n) (j : ℕ → ℤ) (A : ∀ m, Finset (Fin (n m))) (q : ∀ m, Cube (n m)) (m : ℕ) (h : Cube (n m) → ℝ) : ℝ :=
  √(L.N m) * Ex (fun x => h x * fixA (A m) (q m) x * (if lin (L.kr m) x = j m then 1 else 0)) - k0 * Ex (fun x => h x * fixA (A m) (q m) x)

lemma slT_sub (m : ℕ) (h h' : Cube (n m) → ℝ) : slT L j A q m (fun x => h x - h' x) = slT L j A q m h - slT L j A q m h' := by
  simp only [slT, sub_mul, Ex_sub]; ring

lemma slT_mul (m : ℕ) (r : ℝ) (h : Cube (n m) → ℝ) : slT L j A q m (fun x => r * h x) = r * slT L j A q m h := by
  simp only [slT, mul_assoc, Ex_mul_left]; ring

include hv in
/-- Both parts of `slT` are bounded by the exponential moment. -/
lemma slT_le : ∃ K > 0, ∀ᶠ m in atTop, ∀ (h : Cube (n m) → ℝ) (r : ℝ), 0 ≤ r → (∀ x, |h x| ≤ r * (1 + (lin (v m) x) ^ 2)) →
    |slT L j A q m h| ≤ K * r := by
  obtain ⟨C, hC⟩ := L.slice_moment
  refine ⟨5 * |C| + 2, by positivity, ?_⟩
  filter_upwards [hC] with m h1 h r hr hh
  have h2 := h1 (v m) (j m) (hv m)
  have hk : k0 ≤ 1 := by
    rw [k0, sqrt_le_left zero_le_one, one_pow, div_le_one pi_pos]; linarith [pi_gt_three]
  have a1 : |√(L.N m) * Ex (fun x => h x * fixA (A m) (q m) x * (if lin (L.kr m) x = j m then 1 else 0))| ≤ 5 * r * C := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    calc _ ≤ √(L.N m) * Ex (fun x => 5 * r * (exp |lin (v m) x| * (if lin (L.kr m) x = j m then 1 else 0))) := by
          gcongr
          refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
          have i0 : (0 : ℝ) ≤ if lin (L.kr m) x = j m then 1 else 0 := by split_ifs <;> norm_num
          rw [abs_mul, abs_mul, abs_of_nonneg i0, abs_of_nonneg (fixA_nonneg _ _ _), ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ i0
          have := sq_le_exp (lin (v m) x) 0 0 (by simp)
          calc _ ≤ |h x| * 1 := by gcongr; exact fixA_le _ _ _
            _ ≤ r * (1 + lin (v m) x ^ 2) := by rw [mul_one]; exact hh x
            _ ≤ r * (5 * exp |lin (v m) x|) := by gcongr; simpa using this
            _ = _ := by ring
      _ = 5 * r * (√(L.N m) * Ex (fun x => exp |lin (v m) x| * (if lin (L.kr m) x = j m then 1 else 0))) := by rw [Ex_mul_left]; ring
      _ ≤ _ := by gcongr
  have a2 : |k0 * Ex (fun x => h x * fixA (A m) (q m) x)| ≤ 2 * r := by
    rw [abs_mul, abs_of_pos k0_pos]
    calc _ ≤ 1 * Ex (fun x => r * (1 + lin (v m) x * lin (v m) x)) := by
          gcongr
          refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
          rw [abs_mul, abs_of_nonneg (fixA_nonneg _ _ _), ← sq]
          calc _ ≤ |h x| * 1 := by gcongr; exact fixA_le _ _ _
            _ ≤ _ := by rw [mul_one]; exact hh x
      _ = r * (1 + dot (v m) (v m)) := by rw [Ex_mul_left, Ex_add, Ex_const, Ex_lin_mul, one_mul]
      _ ≤ r * (1 + 1) := by gcongr; exact hv m
      _ = _ := by ring
  unfold slT
  refine (abs_sub _ _).trans ((add_le_add a1 a2).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self C) hr]

include hv ho hj hj' hA in
lemma slT_cos (t : ℝ) (c : ℕ → ℝ) : Tendsto (fun m => slT L j A q m fun x => cos (t * (lin (v m) x + c m))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := L.cos_slice_on (t ^ 2) M (half_pos hε)
  have h1 := (Metric.tendsto_nhds.1 ho) (δ / (|t| + 1)) (by positivity)
  have h2 := (Metric.tendsto_nhds.1 hj') δ hδ
  filter_upwards [h, h1, h2, L.N_pos] with m a1 a2 a3 a4
  have hs := sqrt_pos.2 a4
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs, div_lt_iff₀ hs] at a2 a3
  rw [Real.dist_eq, sub_zero]
  have := a1 (t • v m) (t * c m) (j m) (A m) (q m) ?_ ?_ a3.le (hj m) (hA m)
  · have e : ∀ x, t * (lin (v m) x + c m) = lin (t • v m) x + t * c m := fun x => by rw [lin_smul]; ring
    simp only [slT, e]
    linarith
  · rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq]
    nlinarith [hv m, sq_nonneg t]
  · rw [dot_smul_left, abs_mul]
    calc _ ≤ |t| * (δ / (|t| + 1) * √(L.N m)) := by gcongr
      _ = |t| / (|t| + 1) * (δ * √(L.N m)) := by ring
      _ ≤ 1 * (δ * √(L.N m)) := by
        gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _

include hv ho hj hj' hA in
lemma slT_one : Tendsto (fun m => slT L j A q m fun _ => 1) atTop (𝓝 0) := by
  have := slT_cos L v hv ho j hj hj' M A hA q 0 fun _ => 0
  simpa using this

include hv ho hj hj' hc hA in
lemma slT_abs : Tendsto (fun m => slT L j A q m fun x => |lin (v m) x + c m|) atTop (𝓝 0) := by
  have e : ∀ m, slT L j A q m (fun x => |lin (v m) x + c m|)
      = (2 / π) * ∫ t in Set.Ioi (0 : ℝ), slT L j A q m (fun x => 1 - cos (t * (lin (v m) x + c m))) / t ^ 2 := fun m => by
    have h1 := abs_Ex_int (fun x => lin (v m) x + c m) fun x => fixA (A m) (q m) x * (if lin (L.kr m) x = j m then 1 else 0)
    have h2 := abs_Ex_int (fun x => lin (v m) x + c m) fun x => fixA (A m) (q m) x
    have i : ∀ w : Cube (n m) → ℝ, IntegrableOn (fun t => Ex (fun x => (1 - cos (t * (lin (v m) x + c m))) * w x) / t ^ 2) (Set.Ioi 0) := fun w => by
      have : (fun t : ℝ => Ex (fun x => (1 - cos (t * (lin (v m) x + c m))) * w x) / t ^ 2)
          = fun t => (∑ x, (1 - cos (t * (lin (v m) x + c m))) / t ^ 2 * w x) / 2 ^ n m := by
        funext t; unfold Ex; rw [div_right_comm, sum_div]; congr 1; exact sum_congr rfl fun x _ => by ring
      rw [this]
      exact (integrable_finsetSum _ fun x _ => (one_sub_cos_integrable _).mul_const _).div_const _
    simp only [slT, mul_assoc] at h1 h2 ⊢
    rw [h1, h2]
    simp only [sub_div, mul_div_assoc]
    rw [integral_sub ((i _).const_mul _) ((i _).const_mul _), integral_const_mul, integral_const_mul]
    ring
  simp only [e]
  suffices h : Tendsto (fun m => ∫ t in Set.Ioi (0 : ℝ), slT L j A q m (fun x => 1 - cos (t * (lin (v m) x + c m))) / t ^ 2) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), (0 : ℝ))) by simpa using h.const_mul (2 / π)
  set F : ℕ → ℝ → ℝ := fun m t => slT L j A q m (fun x => 1 - cos (t * (lin (v m) x + c m))) / t ^ 2 with hF
  obtain ⟨K, hK, hK'⟩ := slT_le L v hv j A q
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ)) (F := F) (f := fun _ => 0) (fun t => K * (2 * (2 + 2 * C ^ 2)) * (min 1 (t ^ 2) / t ^ 2)) ?_ ?_
    (min_integrable.const_mul _) ?_
  · refine Eventually.of_forall fun m => Measurable.aestronglyMeasurable ?_
    have hc : Continuous fun t : ℝ => slT L j A q m (fun x => 1 - cos (t * (lin (v m) x + c m))) := by
      simp only [slT, Ex]; fun_prop
    exact hc.measurable.div (measurable_id.pow_const 2)
  · filter_upwards [hK'] with m hm
    refine Eventually.of_forall fun t => ?_
    have h1 := hm (fun x => 1 - cos (t * (lin (v m) x + c m))) (2 * min 1 (t ^ 2) * (2 + 2 * C ^ 2)) (by positivity) fun x => by
      rw [abs_of_nonneg (one_sub_cos_nonneg _)]
      refine (one_sub_cos_min _ _).trans ?_
      rw [mul_assoc (2 * min 1 (t ^ 2))]
      gcongr
      have h3 : c m ^ 2 ≤ C ^ 2 := by rw [← sq_abs (c m)]; have := hc m; gcongr
      nlinarith [sq_nonneg (lin (v m) x - c m), sq_nonneg (lin (v m) x * C)]
    simp only [hF]
    rw [norm_div, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg t), ← mul_div_assoc]
    gcongr
    linarith
  · refine Eventually.of_forall fun t => ?_
    have h1 := (slT_one L v hv ho j hj hj' M A hA q).sub (slT_cos L v hv ho j hj hj' M A hA q t c)
    have h2 := h1.div_const (t ^ 2)
    simp only [sub_zero, zero_div] at h2
    exact h2.congr fun m => by simp only [hF]; rw [slT_sub]

include hv ho hj hj' hc hA in
lemma slT_id : Tendsto (fun m => slT L j A q m fun x => lin (v m) x + c m) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hK'⟩ := slT_le L v hv j A q
  set R : ℝ := 2 * K * (2 + 2 * C ^ 2) / ε + 1 with hR
  have hRp : 0 < R := by positivity
  have hCR : ∀ s : ℝ, |s| = R → ∀ m, |c m + s| ≤ C + R := fun s hs m => (abs_add_le _ _).trans (by rw [hs]; linarith [hc m])
  have t1 := slT_abs L v hv ho j hj hj' (fun m => c m + R) (C + R) (hCR R (abs_of_pos hRp)) M A hA q
  have t2 := slT_abs L v hv ho j hj hj' (fun m => c m + -R) (C + R) (hCR (-R) (by rw [abs_neg, abs_of_pos hRp])) M A hA q
  have t3 := ((t1.sub t2).const_mul (1 / 2 : ℝ))
  rw [sub_zero, mul_zero] at t3
  filter_upwards [hK', (Metric.tendsto_nhds.1 t3) (ε / 2) (half_pos hε)] with m h1 h2
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  rw [← slT_sub, ← slT_mul] at h2
  have h3 := h1 (fun x => (lin (v m) x + c m) - 1 / 2 * (|lin (v m) x + (c m + R)| - |lin (v m) x + (c m + -R)|)) ((2 + 2 * C ^ 2) / R)
    (by positivity) fun x => by
      set z := lin (v m) x + c m with hz
      have h5 : |z - 1 / 2 * (|z + R| - |z + -R|)| ≤ z ^ 2 / R := by
        rw [le_div_iff₀ hRp]
        rcases le_total 0 (z + R) with ha | ha <;> rcases le_total 0 (z + -R) with hb | hb
        · rw [abs_of_nonneg ha, abs_of_nonneg hb, show z - 1 / 2 * (z + R - (z + -R)) = z - R by ring, abs_of_nonneg (by linarith)]
          nlinarith
        · rw [abs_of_nonneg ha, abs_of_nonpos hb, show z - 1 / 2 * (z + R - -(z + -R)) = 0 by ring]
          simp; positivity
        · exfalso; linarith
        · rw [abs_of_nonpos ha, abs_of_nonpos hb, show z - 1 / 2 * (-(z + R) - -(z + -R)) = z + R by ring, abs_of_nonpos ha]
          nlinarith
      rw [show lin (v m) x + (c m + R) = z + R by ring, show lin (v m) x + (c m + -R) = z + -R by ring]
      refine h5.trans ?_
      rw [div_mul_eq_mul_div]
      gcongr
      have h3 : c m ^ 2 ≤ C ^ 2 := by rw [← sq_abs (c m)]; have := hc m; gcongr
      nlinarith [sq_nonneg (lin (v m) x - c m), sq_nonneg (lin (v m) x * C)]
  have h4 : K * ((2 + 2 * C ^ 2) / R) < ε / 2 := by
    rw [mul_div_assoc', div_lt_iff₀ hRp, hR]
    field_simp
    linarith
  rw [slT_sub] at h3
  set X := slT L j A q m fun x => lin (v m) x + c m
  set Y := slT L j A q m fun x => 1 / 2 * (|lin (v m) x + (c m + R)| - |lin (v m) x + (c m + -R)|)
  calc |X| = |(X - Y) + Y| := by ring_nf
    _ ≤ |X - Y| + |Y| := abs_add_le _ _
    _ < _ := by linarith

end fixed

/-- The three functions of the form `v` whose means on a slice are compared with the means on the cube. -/
theorem WeakLat.slice_on (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) (j : ℕ → ℤ) (hj : ∀ m, j m % 2 = ((L.p : ℕ) : ℤ))
    (hj' : Tendsto (fun m => (j m : ℝ) / √(L.N m)) atTop (𝓝 0)) (c : ℕ → ℝ) (C : ℝ) (hc : ∀ m, |c m| ≤ C)
    (M : ℕ) (A : ∀ m, Finset (Fin (n m))) (hA : ∀ m, (A m).card ≤ M) (q : ∀ m, Cube (n m)) (g : ℝ → ℝ)
    (hg : g = (fun y => |y|) ∨ g = (fun _ => 1) ∨ g = id) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => g (lin (v m) x + c m) * (if ∀ i ∈ A m, x i = q m i then 1 else 0) * (if lin (L.kr m) x = j m then 1 else 0))
      - k0 * Ex (fun x => g (lin (v m) x + c m) * (if ∀ i ∈ A m, x i = q m i then 1 else 0))| ≤ ε := by
  intro ε hε
  have h : Tendsto (fun m => slT L j A q m fun x => g (lin (v m) x + c m)) atTop (𝓝 0) := by
    rcases hg with rfl | rfl | rfl
    · exact slT_abs L v hv ho j hj hj' c C hc M A hA q
    · exact slT_one L v hv ho j hj hj' M A hA q
    · exact slT_id L v hv ho j hj hj' c C hc M A hA q
  filter_upwards [(Metric.tendsto_nhds.1 h) ε hε] with m hm
  rw [Real.dist_eq, sub_zero] at hm
  exact hm.le

/-- The same without the set `A`. -/
theorem WeakLat.slice (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) (j : ℕ → ℤ) (hj : ∀ m, j m % 2 = ((L.p : ℕ) : ℤ))
    (hj' : Tendsto (fun m => (j m : ℝ) / √(L.N m)) atTop (𝓝 0)) (c : ℕ → ℝ) (C : ℝ) (hc : ∀ m, |c m| ≤ C) (g : ℝ → ℝ)
    (hg : g = (fun y => |y|) ∨ g = (fun _ => 1) ∨ g = id) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => g (lin (v m) x + c m) * (if lin (L.kr m) x = j m then 1 else 0))
      - k0 * Ex (fun x => g (lin (v m) x + c m))| ≤ ε := by
  intro ε hε
  have := L.slice_on v hv ho j hj hj' c C hc 0 (fun _ => ∅) (fun _ => by simp) (fun _ _ => true) g hg ε hε
  simpa using this

end Halfspace.Noise.Round
