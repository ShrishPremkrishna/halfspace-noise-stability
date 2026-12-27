import Noise.RoundSum
import Half.TieAlg

/-! Summable majorants for slice comparisons. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section
variable {n : ℕ → ℕ}

variable {L : WeakLat n}

lemma WeakLat.onSlice_le (L : WeakLat n) (m : ℕ) (j : ℤ)
    {F G : Cube (n m) → ℝ} (h : ∀ x, |F x| ≤ G x) :
    |L.onSlice m j F| ≤ L.onSlice m j G := by
  rw [WeakLat.onSlice, WeakLat.onSlice, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ((abs_Ex_le _).trans (Ex_mono fun x => ?_)) (sqrt_nonneg _)
  split_ifs <;> simp [h]

lemma WeakLat.onSlice_mul (L : WeakLat n) (m : ℕ) (j : ℤ)
    (c : ℝ) (F : Cube (n m) → ℝ) :
    L.onSlice m j (fun x => c * F x) = c * L.onSlice m j F := by
  simp only [WeakLat.onSlice, mul_assoc, Ex_mul_left]; ring

lemma WeakLat.onSlice_add (L : WeakLat n) (m : ℕ) (j : ℤ)
    (F G : Cube (n m) → ℝ) :
    L.onSlice m j (fun x => F x + G x) = L.onSlice m j F + L.onSlice m j G := by
  simp only [WeakLat.onSlice, add_mul, Ex_add, mul_add]

def Major (L : WeakLat n) (H : ∀ m, Cube (n m) → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ m in atTop, Ex (H m) ≤ K ∧ ∀ j, L.onSlice m j (H m) ≤ K

variable {U V : ∀ m, Cube (n m) → ℝ}

lemma Major.add (hu : Major L U) (hv : Major L V) : Major L fun m x => U m x + V m x := by
  obtain ⟨A,ha,hu⟩ := hu
  obtain ⟨B,hb,hv⟩ := hv
  refine ⟨A+B, by positivity, ?_⟩
  filter_upwards [hu,hv] with m h1 h2
  rw [Ex_add]
  refine ⟨add_le_add h1.1 h2.1, fun j => ?_⟩
  rw [WeakLat.onSlice_add]
  exact add_le_add (h1.2 j) (h2.2 j)

lemma Major.mul (hu : Major L U) {c : ℝ} (hc : 0 < c) : Major L fun m x => c * U m x := by
  obtain ⟨A,ha,hu⟩ := hu
  refine ⟨c*A, by positivity, ?_⟩
  filter_upwards [hu] with m h
  rw [Ex_mul_left]
  refine ⟨mul_le_mul_of_nonneg_left h.1 hc.le, fun j => ?_⟩
  rw [WeakLat.onSlice_mul]
  exact mul_le_mul_of_nonneg_left (h.2 j) hc.le

lemma Major.quartic (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) {B : ℝ}
    (hv : ∀ᶠ m in atTop, dot (v m) (v m) ≤ B) :
    Major L fun m x => 1 + lin (v m) x ^ 4 := by
  obtain ⟨C, hC⟩ := L.slice_moment
  refine ⟨1 + 3 * B ^ 2 + (1 + B ^ 2 * 24) * |C|, by positivity, ?_⟩
  filter_upwards [hC,hv] with m hm hv
  have hB := (dot_self_nonneg _).trans hv
  constructor
  · rw [Ex_add, Ex_const, Ex_four]
    refine (add_le_add le_rfl ((sub_le_self _ (by positivity)).trans ?_)).trans
      (le_add_of_nonneg_right (by positivity))
    have := dot_self_nonneg (v m)
    gcongr
  intro j
  have e (x) : |1 + lin (v m) x ^ 4| ≤ (1 + B ^ 2 * 24) * exp |lin (hat (v m)) x| := by
    rw [abs_of_nonneg (by positivity), lin_hat (v m), mul_pow,
      show √(dot (v m) (v m)) ^ 4 = dot (v m) (v m) ^ 2 by
        rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt (dot_self_nonneg _)]]
    let y := lin (hat (v m)) x
    have he := pow_div_factorial_le_exp |y| (abs_nonneg _) 4
    rw [div_le_iff₀ (by positivity), Even.pow_abs (by decide)] at he
    norm_num [Nat.factorial] at he
    have hy : y ^ 4 ≤ 24 * exp |y| := by linarith
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (one_le_exp_iff.mpr (abs_nonneg _))
      (mul_le_mul (pow_le_pow_left₀ (dot_self_nonneg _) hv 2) hy (by positivity) (by positivity))
  have h := L.onSlice_le m j e
  rw [WeakLat.onSlice_mul] at h
  exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left
    ((hm _ j (hat_self_le _)).trans (le_abs_self C)) (by positivity)).trans
    (le_add_of_nonneg_left (by positivity))))

def Dominated (L : WeakLat n) (F : ∀ m, ℤ → Cube (n m) → ℝ) : Prop :=
  ∃ H, Major L H ∧ ∀ᶠ m in atTop, ∀ j x, |F m j x| * (1 + (j : ℝ) ^ 2) ≤ H m x

variable {F G : ∀ m, ℤ → Cube (n m) → ℝ}

lemma Dominated.sub (hf : Dominated L F) (hg : Dominated L G) :
    Dominated L fun m j x => F m j x - G m j x := by
  obtain ⟨U,hu,hf⟩ := hf
  obtain ⟨V,hv,hg⟩ := hg
  refine ⟨_, hu.add hv, ?_⟩
  filter_upwards [hf, hg] with m h k j x
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [add_mul]
  exact add_le_add (h j x) (k j x)

lemma Dominated.bounds (hf : Dominated L F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ j : ℤ,
      |L.onSlice m j (F m j)| ≤ C * (1 / (1 + (j : ℝ) ^ 2)) ∧
      |Ex (F m j)| ≤ C * (1 / (1 + (j : ℝ) ^ 2)) := by
  obtain ⟨H, ⟨C,hC,h⟩, hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hf] with m hm h1 j
  have e (x) : |(1 + (j : ℝ) ^ 2) * F m j x| ≤ H m x := by
    rw [abs_mul, abs_of_nonneg (by positivity), mul_comm]; exact h1 _ _
  have h2 := (L.onSlice_le m j e).trans (hm.2 j)
  have h3 := (abs_Ex_le _).trans ((Ex_mono e).trans hm.1)
  rw [WeakLat.onSlice_mul, abs_mul, abs_of_nonneg (by positivity), mul_comm] at h2
  rw [Ex_mul_left, abs_mul, abs_of_nonneg (by positivity), mul_comm] at h3
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨h2,h3⟩

theorem Dominated.sum (hf : Dominated L F) (h : Match L F)
    (f g : ∀ m, Cube (n m) → ℝ)
    (hp : ∀ᶠ m in atTop, ∀ x j, lin (L.kr m) x = (j : ℤ) → F m j x = f m x)
    (hg : ∀ᶠ m in atTop, ∀ x, HasSum (fun l => F m (J L.p l) x) (g m x)) :
    Tendsto (fun m => √(L.N m) * Ex (f m) - k0 * Ex (g m)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hf.bounds
  refine sum_slices L h f g hp hg (C := C + k0 * C) ?_
  filter_upwards [hc] with m hm j
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos k0_pos, add_mul, mul_assoc]
  exact add_le_add (hm j).1 (mul_le_mul_of_nonneg_left (hm j).2 k0_pos.le)

theorem Dominated.negligible (hf : Dominated L F) (f : ∀ m, Cube (n m) → ℝ)
    (hp : ∀ᶠ m in atTop, ∀ x j, lin (L.kr m) x = (j : ℤ) → F m j x = f m x)
    (hz : ∀ j : ℤ, j % 2 = (L.p.val : ℤ) → Tendsto (fun m => L.onSlice m j (F m j)) atTop (𝓝 0)) :
    Tendsto (fun m => √(L.N m) * Ex (f m)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := hf.bounds
  have ht : Tendsto (fun m => ∑' l, L.onSlice m (J L.p l) (F m (J L.p l)))
      atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((weight_summable.comp_injective (J_inj L.p)).mul_left C) (fun l => hz _ (J_mod L.p l)) ?_
    filter_upwards [hc] with m hm l
    rw [Real.norm_eq_abs]
    exact (hm _).1
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hp] with m hm
  exact (L.onSlice_sum m (F m) (f m) hm).tsum_eq

end
end Halfspace.Noise.Round
