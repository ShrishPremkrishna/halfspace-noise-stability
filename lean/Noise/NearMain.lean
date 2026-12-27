import Noise.NearHead
import Noise.KernelThreshold

/-! Every halfspace near correlation one: a failing sequence is regular after the odd lift.
NearOne.md, sections 0, 3 and 4. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ}

/-- Every halfspace beats the Gaussian value at all correlations in one interval [r₀,1). -/
def NearOneGoal : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, r₀ ≤ r → r < 1 →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → (∑ i, a i ^ 2) = 1 →
      2 / π * Real.arcsin r < stab r (threshold a s b)

def NearOneRigidity : Prop := ¬ NearOneGoal → ∃ n, Nonempty (EndSeq n)

theorem k0_mul : k0 * k0 = 2 / π := by rw [← sq, k0_sq]

theorem two_div_pi_bounds : 0.63 < 2 / π ∧ 2 / π ≤ 1 := by
  constructor
  · rw [lt_div_iff₀ pi_pos]; linarith [pi_lt_d2]
  · rw [div_le_one pi_pos]; linarith [pi_gt_three]

theorem gauss_loss {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2) :
    2 / π * d ≤ (1 - G (1 - 2 * d ^ 2)) / 2 := by
  have h1 : arcsin (1 - 2 * d ^ 2) ≤ π / 2 - 2 * d := by
    rw [← arcsin_sin (x := π / 2 - 2 * d) (by linarith [pi_gt_three]) (by linarith),
      sin_pi_div_two_sub]
    exact monotone_arcsin (by linarith [one_sub_sq_div_two_le_cos (x := 2 * d)])
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / π)
  have h3 : 2 / π * (π / 2) = 1 := by field_simp
  unfold G
  linarith

/-- The disagreement probability of a homogeneous sign at flip probability d². -/
def disagree (a : Fin n → ℝ) (d : ℝ) :=
  (1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x))) / 2

theorem disagree_le (a : Fin n → ℝ) (hs : ∀ x, lin a x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hd' : d ≤ 1 / 2) : disagree a d ≤ d * (dot (affineChow a 0) (maskDir a d) + d) := by
  have h := mask_bound a 0 hs hd (by nlinarith)
  simp only [sub_zero] at h
  rw [disagree]
  linarith

/-- Section 3: one large coefficient loses a fixed fraction of the disagreement. -/
theorem large_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ {n : ℕ} (a : Fin n → ℝ) (d : ℝ), ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → 0 < d → d ≤ η → ∀ i, ε < |a i| → disagree a d < 2 / π * d := by
  obtain ⟨hK, hK'⟩ := two_div_pi_bounds
  set e := exp (-ε ^ 2 / 2) with he
  have he1 : e < 1 := by rw [he, exp_lt_one_iff]; nlinarith [sq_pos_of_pos hε]
  have he0 : 0 < e := exp_pos _
  set γ := 2 / π * (1 - e) / 2 with hγ
  have hγ0 : 0 < γ := by have : 0 < 1 - e := by linarith
                         positivity
  set τ := min (1 / 2) (γ / 16800) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  have hτ2 : 4200 * τ ≤ γ / 4 := by linarith [min_le_right (1 / 2) (γ / 16800)]
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (ε / 40) ^ 2 by positivity)
    (show 1 - τ ^ 2 < 1 by nlinarith [sq_pos_of_pos hτ0])
  have hN3 : (0 : ℝ) < N + 3 := by positivity
  set η := min (1 / 2) (min (γ / 2) (1 / 20) / (N + 3)) with hη
  refine ⟨η, by positivity, min_le_left _ _, fun {n} a d ha hs hd hdη i hi => ?_⟩
  have hd1 : d ≤ 1 / 2 := hdη.trans (min_le_left _ _)
  have hd2 : (N + 3) * d ≤ min (γ / 2) (1 / 20) := by
    have := hdη.trans (min_le_right _ _)
    rwa [le_div_iff₀ hN3, mul_comm] at this
  have hsq : d ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq1 : d ^ 2 ≤ 1 := by linarith
  refine (disagree_le a hs hd hd1).trans_lt ?_
  rw [mul_comm (2 / π)]
  refine mul_lt_mul_of_pos_left ?_ hd
  obtain ⟨H, h0, hc, hh⟩ := choose_head a ha i hτ0 hτ1 N
  have hc' : (H.card : ℝ) * d ≤ (N + 1) * d := by
    gcongr; exact_mod_cast hc
  have hb := head_bound H a (maskDir a d) (maskDir_small a hd hsq1)
  have hi' : ε < |onHead H a i| := by simpa [onHead, h0] using hi
  have hS1 : √(dot (offHead H a) (offHead H a)) ≤ 1 := by
    refine (sqrt_le_sqrt ((dot_offHead_le H a).trans_eq ?_)).trans_eq sqrt_one
    rw [dot_self_eq, ha]
  rcases hh with ⟨hT, hr⟩ | hT
  · have h1 := (Ex_mono fun y => rest_regular H a hd hsq hτ0 hτ1 hT hr (lin (onHead H a) y))
    rw [Ex_add, Ex_const, Ex_mul_right] at h1
    have h2 := mul_le_mul_of_nonneg_right (slope_mean (onHead H a) i hε hi' hT hS1)
      (show 0 ≤ k0 * (1 + 2 * d ^ 2) by have := k0_pos; positivity)
    have h3 : k0 * ((1 + e) / 2) * (k0 * (1 + 2 * d ^ 2)) =
        2 / π * ((1 + e) / 2) + 2 / π * ((1 + e) / 2) * (2 * d ^ 2) := by
      rw [← k0_mul]; ring
    have h4 : 2 / π * ((1 + e) / 2) * (2 * d ^ 2) ≤ 1 * d :=
      mul_le_mul ((mul_le_of_le_one_left (by linarith) hK').trans (by linarith)) (by nlinarith) (by positivity)
        zero_le_one
    rw [h3] at h2
    have h5 : 2 / π * ((1 + e) / 2) = 2 / π - γ := by rw [hγ]; ring
    linarith [hd2.trans (min_le_left _ _)]
  · have h1 := (Ex_mono fun y => rest_window (offHead H a) (offHead H (maskDir a d))
      ((dot_offHead_le H _).trans (maskDir_norm a hd hsq1)) (lin (onHead H a) y) hε)
    rw [Ex_add, Ex_const] at h1
    have h2 := window_half (onHead H a) i hi'
    have h3 : √(dot (offHead H a) (offHead H a)) ≤ ε / 40 :=
      (sqrt_le_sqrt (hT.trans hN.le)).trans_eq (sqrt_sq (by positivity))
    have h4 : 2 / ε * √(dot (offHead H a) (offHead H a)) ≤ 1 / 20 := by
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      field_simp; norm_num
    linarith [hd2.trans (min_le_right _ _)]

/-- Section 4: a bound with the loss for all homogeneous halfspaces with small coefficients. -/
theorem small_bound (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hs : ∀ x, lin a x ≠ 0) {d h : ℝ}
    (hd : 0 < d) (hd' : d ≤ 1 / 2) (hh : 0 < h) (hh' : h ≤ 1 / 2) (hl : ∀ i, |a i| ≤ h) :
    disagree a d ≤ d * (2 / π + 2 * d + 4200 * h - k0 * endSaving * endLoss a d) := by
  refine (disagree_le a hs hd hd').trans (mul_le_mul_of_nonneg_left ?_ hd.le)
  have hsq : d ^ 2 ≤ 1 / 4 := by nlinarith
  have hsq1 : d ^ 2 ≤ 1 := by linarith
  have h1 := affine_chow_bound a 0 ha hh hh' hl
  have h0 : radialSlope 0 = k0 := by simp [radialSlope]
  rw [h0] at h1
  have h2 : dot (affineChow a 0 - k0 • a) (maskDir a d) ≤ 4200 * h := by
    refine (le_abs_self _).trans ((abs_dot_le _ _).trans ?_)
    calc
      _ ≤ (4200 * h) * 1 := mul_le_mul h1
        ((sqrt_le_sqrt (maskDir_norm a hd hsq1)).trans_eq sqrt_one) (sqrt_nonneg _)
        (by positivity)
      _ = _ := mul_one _
  rw [dot_sub_left, dot_smul_left] at h2
  have h3 := mul_le_mul_of_nonneg_left
    ((maskDir_test a a hd hsq1).trans (sparse_loss a ha hd hsq)) k0_pos.le
  have h4 : k0 * (k0 + 2 * d ^ 2 * k0 - endSaving * endLoss a d) =
      2 / π + 2 / π * (2 * d ^ 2) - k0 * endSaving * endLoss a d := by rw [← k0_mul]; ring
  rw [h4] at h3
  have h5 : 2 / π * (2 * d ^ 2) ≤ 1 * d :=
    mul_le_mul two_div_pi_bounds.2 (by nlinarith) (by positivity) zero_le_one
  linarith

/-- The Proposition of NearOne.md. -/
theorem near_rigid {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ {n : ℕ} (a : Fin n → ℝ) (d : ℝ), ∑ i, a i ^ 2 = 1 →
      (∀ x, lin a x ≠ 0) → 0 < d → d ≤ η →
      stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x)) ≤ G (1 - 2 * d ^ 2) →
      (∀ i, |a i| ≤ ε) ∧ endLoss a d ≤ ε := by
  have hc : 0 < k0 * endSaving := mul_pos k0_pos endSaving_pos
  set c := k0 * endSaving
  set h := min (min ε (1 / 2)) (c * ε / 8400) with hh
  have h0 : 0 < h := by positivity
  have h1 : h ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : h ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : h ≤ c * ε / 8400 := min_le_right _ _
  obtain ⟨η, hη, hη', key⟩ := large_bound h0
  refine ⟨min η (c * ε / 4), by positivity, (min_le_left _ _).trans hη',
    fun {n} a d ha hs hd hd' hf => ?_⟩
  have hd1 := hd'.trans (min_le_left _ _)
  have hd2 := hd'.trans (min_le_right _ _)
  have hg : 2 / π * d ≤ disagree a d := by
    have := gauss_loss hd (hd1.trans hη')
    unfold disagree
    linarith
  have hl (i : Fin n) : |a i| ≤ h := by
    by_contra! hi
    exact absurd (key a d ha hs hd hd1 i hi) (not_lt.mpr hg)
  refine ⟨fun i => (hl i).trans h1, ?_⟩
  have hb := hg.trans (small_bound a ha hs hd (hd1.trans hη') h0 h2 hl)
  rw [mul_comm] at hb
  have hb' := le_of_mul_le_mul_left hb hd
  refine le_of_mul_le_mul_left ?_ hc
  change _ ≤ c * ε
  linarith

theorem near_one_rigidity : NearOneRigidity := by
  intro hN
  have step (m : ℕ) : ∃ (n : ℕ) (a : Fin n → ℝ) (d : ℝ), ∑ i, a i ^ 2 = 1 ∧
      (∀ x, lin a x ≠ 0) ∧ 0 < d ∧ d ≤ 1 / ((m : ℝ) + 1) ∧ 0 < 1 - 2 * d ^ 2 ∧
      stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x)) ≤ G (1 - 2 * d ^ 2) ∧
      (∀ i, |a i| ≤ 1 / ((m : ℝ) + 1)) ∧ endLoss a d ≤ 1 / ((m : ℝ) + 1) := by
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨η, hη, hη', key⟩ := near_rigid hm
    set t := min η (1 / ((m : ℝ) + 1)) with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t ≤ 1 / 2 := (min_le_left _ _).trans hη'
    by_contra! hc
    refine hN ⟨1 - 2 * t ^ 2, by nlinarith, by nlinarith [sq_pos_of_pos ht0],
      fun r hr hr' n a s b hb ha => ?_⟩
    by_contra! hf
    have hr0 : 0 < r := by nlinarith
    set d := √((1 - r) / 2) with hd
    have hd0 : 0 < d := sqrt_pos.mpr (by linarith)
    have hd2 : d ^ 2 = (1 - r) / 2 := sq_sqrt (by linarith)
    have hrd : 1 - 2 * d ^ 2 = r := by rw [hd2]; ring
    have hdt : d ≤ t := le_of_sq_le_sq (by rw [hd2]; linarith) ht0.le
    have hai (i : Fin n) : |a i| ≤ |s| + 1 := by
      have h1 : a i ^ 2 ≤ 1 := by
        rw [← ha, ← dot_self_eq]; exact sq_le_dot a i
      linarith [(sq_le_one_iff_abs_le_one _).mp h1, abs_nonneg s]
    obtain ⟨u, hu, -, hs, hst⟩ := threshold_lift a s b hb ha hai (lt_add_one _)
    have hfu : stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin u x)) ≤ G (1 - 2 * d ^ 2) := by
      rw [hrd]; exact (hst r hr0.le hr'.le).trans hf
    obtain ⟨k1, k2⟩ := key u d hu hs hd0 (hdt.trans (min_le_left _ _)) hfu
    exact absurd k2 (not_le.mpr (hc (n + 1) u d hu hs hd0 (hdt.trans (min_le_right _ _))
      (by rw [hrd]; exact hr0) hfu k1))
  choose n a d h1 h2 h3 h4 h5 h6 h7 h8 using step
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact ⟨n, ⟨{
    a := a
    h := fun m => 1 / ((m : ℝ) + 1)
    d := d
    unit := h1
    strict := h2
    h_pos := fun m => by positivity
    le := h7
    h_zero := lim
    d_pos := h3
    r_pos := h5
    d_zero := squeeze_zero (fun m => (h3 m).le) h4 lim
    loss_pos := fun m => endLoss_pos (h1 m) (h3 m)
    loss_zero := squeeze_zero (fun m => (endLoss_pos (h1 m) (h3 m)).le) h8 lim
    fail := h6 }⟩⟩

/-- The interval near one and the compact range cover everything. -/
theorem full_of_near (near : NearOneGoal) (compact : CompactGoal) : FullGoal := by
  obtain ⟨r₀, h0, h1, h⟩ := near
  obtain ⟨δ, hδ, k⟩ := compact r₀ h0 h1
  refine ⟨δ, hδ, fun r hr hr' => ?_⟩
  rcases le_total r r₀ with e | e
  · exact k r hr e
  · exact fun n a s b hb ha _ => h r e hr' n a s b hb ha

theorem end_rigidity : EndRigidity := fun compact full =>
  near_one_rigidity fun near => full (full_of_near near compact)

/-- The endpoint chain gives every halfspace near correlation one, without CompactGoal. -/
theorem near_of_endpoint (est : EndEstimates) (smooth : EndSmooth) (cross : EndCross)
    (proj : EndProjections) (rounding : EndRounding) : NearOneGoal := by
  by_contra h
  obtain ⟨n, ⟨s⟩⟩ := near_one_rigidity h
  obtain ⟨q, hq⟩ := smooth est
  exact rounding est q hq (cross est q) (proj est q) s

/-- Peres' theorem with its sharp constant, uniformly over all halfspaces. The left side is
the disagreement probability at flip probability d². -/
theorem peres_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → d ≤ η →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 → (∑ i, a i ^ 2) = 1 →
        (1 - stab (1 - 2 * d ^ 2) (threshold a s b)) / 2 ≤ (2 / π + ε) * d := by
  set h := min (1 / 2) (ε / 8400) with hh
  have h0 : 0 < h := by positivity
  obtain ⟨η, hη, hη', key⟩ := large_bound h0
  refine ⟨min η (ε / 4), by positivity, fun d hd hd' n a s b hb ha => ?_⟩
  have hd1 := (hd'.trans (min_le_left _ _)).trans hη'
  have hai (i : Fin n) : |a i| ≤ |s| + 1 := by
    have h1 : a i ^ 2 ≤ 1 := by
      rw [← ha, ← dot_self_eq]; exact sq_le_dot a i
    linarith [(sq_le_one_iff_abs_le_one _).mp h1, abs_nonneg s]
  obtain ⟨u, hu, -, hs, hst⟩ := threshold_lift a s b hb ha hai (lt_add_one _)
  have h1 := hst (1 - 2 * d ^ 2) (by nlinarith) (by nlinarith [sq_nonneg d])
  suffices disagree u d ≤ (2 / π + ε) * d by unfold disagree at this; linarith
  by_cases hl : ∀ i, |u i| ≤ h
  · refine (small_bound u hu hs hd hd1 h0 (min_le_left _ _) hl).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hd.le
    linarith [min_le_right (1 / 2) (ε / 8400), hd'.trans (min_le_right _ _),
      mul_pos (mul_pos k0_pos endSaving_pos) (endLoss_pos hu hd)]
  · push Not at hl
    obtain ⟨i, hi⟩ := hl
    exact (key u d hu hs hd (hd'.trans (min_le_left _ _)) i hi).le.trans
      (mul_le_mul_of_nonneg_right (by linarith) hd.le)

end
end Halfspace.Noise
