import Noise.RoundSpec
import Half.CaseII

/-! On the parity lattice an integral shift hits zero precisely on one parity.
The continuous squared sawtooth at that shift is the indicator of this event. -/

namespace Halfspace.Noise.Round.Many
open Real Filter Finset Topology
noncomputable section

def tie (x : ℝ) : ℝ := if x = 0 then 1 else 0

lemma tie_sum (p : Fin 2) (y : ℤ) :
    HasSum (fun l => tie (J p l + (y : ℝ))) (sd p y ^ 2) := by
  have h (l : ℤ) : (J p l : ℝ) + y = 0 ↔ J p l = -y := by
    rw [← Int.cast_add, Int.cast_eq_zero, eq_neg_iff_add_eq_zero]
  rw [sd_int]
  by_cases hy : y % 2 = (p.val : ℤ)
  · obtain ⟨l,hl⟩ := J_surj (p := p) (j := -y) (by omega)
    simp only [tie, h, ← hl, (J_inj p).eq_iff, hy, ite_true]
    exact hasSum_ite_eq l 1
  · have hn (l) : J p l ≠ -y := by have := J_mod p l; omega
    simp only [tie, h, hn, hy, ite_false]
    exact hasSum_zero

lemma sd_upper (p : Fin 2) (x : ℝ) (y : ℤ) :
    sd p x ^ 2 ≤ sd p y ^ 2 + (x - y) ^ 2 := by
  rw [sd_int]
  split_ifs with h
  · exact (pow_le_one₀ (sd_nonneg _ _) (sd_le_one _ _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))
  have hb : sd p x ≤ |x - y| := by
    fin_cases p
    · have e : y = 2 * (y / 2) + 1 := by simp at h; omega
      refine (sd0_le x (y / 2)).trans_eq ?_
      congr 2
      exact_mod_cast e.symm
    · have e : y = 2 * (y / 2) := by simp at h; omega
      refine (sd1_le x (y / 2)).trans_eq ?_
      congr 2
      exact_mod_cast e.symm
  rw [zero_add, ← sq_abs (x - _)]
  exact pow_le_pow_left₀ (sd_nonneg _ _) hb _

variable {N : ℕ} {A : Finset (Fin N)} {v : Fin N → ℝ}

lemma parity_mean (p : Fin 2) (hv : IsHalf A v) (he : Even A.card) (ha : 4 ≤ A.card) :
    Ex (fun x => sd p (lin v x) ^ 2) = 1/2 := by
  obtain ⟨ν,hν,h⟩ := half_vals hv he p
  rw [← prod_sg_half (A := A) (card_pos.mp (by omega)) hν]
  refine Ex_congr fun x => ?_
  obtain ⟨y,hy,_,hm⟩ := h x
  rw [hy, sd_int]; simp only [hm]

lemma parity_lower (p : Fin 2) (hv : IsHalf A v) (he : Even A.card) (ha : 4 ≤ A.card)
    {u : Fin N → ℝ} (hu : dot u u = 1) :
    1/5 ≤ Ex (fun x => |lin u x| * sd p (lin v x) ^ 2) := by
  obtain ⟨ν,hν,h⟩ := half_vals hv he p
  refine (cond_lower A ha ν hν u hu).trans_eq (Ex_congr fun x => ?_)
  obtain ⟨y,hy,_,hm⟩ := h x
  rw [hy, sd_int]; simp only [hm]

lemma deficit_upper (p : Fin 2) (hv : IsHalf A v) (he : Even A.card) (ha : 4 ≤ A.card)
    (w : Fin N → ℝ) :
    Ex (fun x => sd p (lin w x) ^ 2) ≤ 1/2 + dot (w-v) (w-v) := by
  rw [← parity_mean p hv he ha, ← Ex_sq, ← Ex_add]
  obtain ⟨_,_,h⟩ := half_vals hv he p
  refine Ex_mono fun x => ?_
  obtain ⟨y,hy,_,_⟩ := h x
  rw [lin_sub, hy]; exact sd_upper _ _ _

variable {n : ℕ → ℕ} {L : WeakLat n} {a : ∀ m, Finset (Fin (n m))}
  {u : ∀ m, Fin (n m) → ℝ} {M : ℕ}

lemma half_bound (hv : ∀ m, IsHalf (a m) (u m)) (hM : ∀ m, (a m).card ≤ M) (m : ℕ) :
    dot (u m) (u m) ≤ (M : ℝ) / 4 := by
  rw [half_dot (hv m)]
  gcongr
  exact hM m

lemma tie_limit (hv : ∀ m, IsHalf (a m) (u m)) (he : ∀ m, Even (a m).card)
    (hM : ∀ m, (a m).card ≤ M) {f : ∀ m, Cube (n m) → ℝ} (hf : Good L a f)
    (hmajor : Major L fun m x => |f m x| * (1 + lin (u m) x ^ 2)) :
    Tendsto (fun m => √(L.N m) * Ex (fun x => f m x * tie (lin (L.kr m + u m) x))
      - k0 * Ex (fun x => f m x * sd L.p (lin (u m) x) ^ 2)) atTop (𝓝 0) := by
  let F := fun m (j : ℤ) x => tie (j + lin (u m) x)
  have hdom : Dominated L fun m j x => f m x * F m j x := by
    refine ⟨_,hmajor,Eventually.of_forall fun m j x => ?_⟩
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold F tie
    split_ifs with h
    · rw [eq_neg_of_add_eq_zero_left h, neg_sq, abs_one, one_mul]
    · rw [abs_zero, zero_mul]; positivity
  have hm := match_dep L hM hf F (K := 1)
    (fun _ _ _ => by unfold F tie; split_ifs <;> simp)
    (fun m j x y h => by unfold F; rw [lin_dep (hv m).2 h])
  refine hdom.sum hm _ _ (Eventually.of_forall fun m x j h => ?_)
    (Eventually.of_forall fun m x => ?_)
  · rw [lin_add, h]
  · obtain ⟨_,_,hy⟩ := half_vals (hv m) (he m) L.p
    obtain ⟨y,h,_,_⟩ := hy x
    unfold F
    rw [h]
    exact (tie_sum L.p y).mul_left _

lemma major_mono {F G : ∀ m, Cube (n m) → ℝ} (hg : Major L G)
    (h : ∀ m x, |F m x| ≤ G m x) : Major L F := by
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨C,hC,?_⟩
  filter_upwards [hg] with m hm
  exact ⟨(Ex_mono fun x => (le_abs_self _).trans (h m x)).trans hm.1,
    fun j => (le_abs_self _).trans ((L.onSlice_le m j (h m)).trans (hm.2 j))⟩

lemma major_prod {z : ∀ m, Fin (n m) → ℝ} {B : ℝ} (L : WeakLat n)
    (hz : ∀ m, dot (z m) (z m) ≤ 1) (hu : ∀ᶠ m in atTop, dot (u m) (u m) ≤ B) :
    Major L fun m x => |lin (z m) x| * (1 + lin (u m) x ^ 2) := by
  refine major_mono ((Major.quartic L z (Eventually.of_forall hz)).add
    (Major.quartic L u hu)) fun m x => ?_
  rw [abs_of_nonneg (by positivity)]
  generalize lin (z m) x = y
  generalize lin (u m) x = t
  nlinarith [sq_abs y, sq_nonneg (|y|-1), sq_nonneg (|y|-t^2), sq_nonneg (y^2-1/2)]

lemma ties_exist (L : WeakLat n) (hv : ∀ m, IsHalf (a m) (u m)) (he : ∀ m, Even (a m).card)
    (ha : ∀ m, 4 ≤ (a m).card) (hM : ∀ m, (a m).card ≤ M) :
    ∀ᶠ m in atTop, ∃ x, lin (L.kr m + u m) x = 0 := by
  have h := tie_limit hv he hM (good_one L hM) (by
    refine major_mono ((Major.quartic L u (Eventually.of_forall (half_bound hv hM))).mul
      (show (0 : ℝ) < 2 by norm_num)) fun m x => ?_
    rw [abs_one, one_mul, abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (lin (u m) x ^ 2 - 1)])
  simp only [one_mul, parity_mean L.p (hv _) (he _) (ha _)] at h
  filter_upwards [h.eventually (lt_mem_nhds (show -k0 / 2 < 0 by linarith [k0_pos]))]
    with m hm
  by_contra! hn
  simp only [tie, hn, ite_false, Ex_const, mul_zero] at hm
  linarith

end
end Halfspace.Noise.Round.Many
