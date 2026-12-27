import Noise.RoundContinuous
import Half.Fold

/-! Summing local comparisons on a parity lattice. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section
variable {n : ℕ → ℕ}

def J (p : Fin 2) (l : ℤ) : ℤ := 2 * l + p.val

lemma J_mod (p : Fin 2) (l : ℤ) : J p l % 2 = (p.val : ℤ) := by
  unfold J; omega

lemma J_inj (p : Fin 2) : Function.Injective (J p) := by
  intro a b h
  unfold J at h; omega

lemma J_surj {p : Fin 2} {j : ℤ} (hj : j % 2 = (p.val : ℤ)) : ∃ l, J p l = j := by
  exact ⟨j / 2, by unfold J; omega⟩

lemma weight_summable : Summable fun j : ℤ => 1 / (1 + (j : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    ((summable_one_div_int_pow (p := 2)).2 (by norm_num) |>.add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  rcases eq_or_ne j 0 with rfl | h
  · simp
  · have : 0 < (j : ℝ) ^ 2 := by
      have : (j : ℝ) ≠ 0 := by exact_mod_cast h
      positivity
    simp only [h, ite_false, add_zero]
    gcongr; linarith

lemma Ex_hasSum {N : ℕ} {f : ℤ → Cube N → ℝ} {g : Cube N → ℝ}
    (h : ∀ x, HasSum (fun l => f l x) (g x)) : HasSum (fun l => Ex (f l)) (Ex g) := by
  unfold Ex
  exact (hasSum_sum fun x (_ : x ∈ univ) => h x).div_const _

variable (L : WeakLat n)

def WeakLat.onSlice (m : ℕ) (j : ℤ) (F : Cube (n m) → ℝ) :=
  √(L.N m) * Ex (fun x => F x * (if lin (L.kr m) x = j then 1 else 0))

lemma WeakLat.pick (m : ℕ) (x : Cube (n m)) : ∃ l, lin (L.kr m) x = J L.p l := by
  obtain ⟨j, hj, hpar⟩ := lin_int' (L.k m) x
  obtain ⟨l, hl⟩ := J_surj (hpar.trans (L.par m))
  exact ⟨l, hl.symm ▸ hj⟩

lemma WeakLat.onSlice_sum (m : ℕ) (F : ℤ → Cube (n m) → ℝ) (g : Cube (n m) → ℝ)
    (he : ∀ x j, lin (L.kr m) x = (j : ℤ) → F j x = g x) :
    HasSum (fun l => L.onSlice m (J L.p l) (F (J L.p l))) (√(L.N m) * Ex g) := by
  unfold WeakLat.onSlice
  refine HasSum.mul_left _ (Ex_hasSum ?_)
  intro x
  obtain ⟨l, hl⟩ := L.pick m x
  let u := fun r => F (J L.p r) x * (if lin (L.kr m) x = J L.p r then 1 else 0)
  have hu : u l = g x := by simp only [u, he x _ hl, hl, ite_true, mul_one]
  change HasSum u (g x)
  rw [← hu]
  refine hasSum_single l fun r hr => ?_
  have hn : lin (L.kr m) x ≠ J L.p r := fun h =>
    hr (J_inj L.p (by exact_mod_cast h.symm.trans hl))
  simp [u, hn]

def Match (F : ∀ m, ℤ → Cube (n m) → ℝ) : Prop :=
  ∀ j : ℤ, j % 2 = (L.p.val : ℤ) →
    Tendsto (fun m => L.onSlice m j (F m j) - k0 * Ex (F m j)) atTop (𝓝 0)

lemma match_of_good {F : ∀ m, ℤ → Cube (n m) → ℝ}
    (h : ∀ j : ℤ, j % 2 = (L.p.val : ℤ) → Good L (fun _ => ∅) (fun m => F m j)) :
    Match L F := by
  intro j hj
  simpa [WeakLat.onSlice, slT, fixA] using h j hj j hj (fun _ _ => true)

lemma match_dep {A : ∀ m, Finset (Fin (n m))} {M : ℕ} (hA : ∀ m, (A m).card ≤ M)
    {h : ∀ m, Cube (n m) → ℝ} (hh : Good L A h)
    (F : ∀ m, ℤ → Cube (n m) → ℝ) {K : ℝ} (hF : ∀ m j x, |F m j x| ≤ K)
    (hd : ∀ m j, DepOn (A m) (F m j)) :
    Match L (fun m j x => h m x * F m j x) := by
  intro j hj
  let G := fun m j' x => if j' = j then F m j x else 0
  have hK := (abs_nonneg _).trans (hF 0 j fun _ => true)
  have e := slice_dep L hA hh j.natAbs K G
    (fun m j' x => by unfold G; split_ifs; exact hF _ _ _; simpa using hK)
    (fun m j' x y he => by unfold G; rw [hd m j x y he])
  have hi : j ∈ Icc (-(j.natAbs : ℤ)) j.natAbs := mem_Icc.mpr (by omega)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [e (ε / 2) (half_pos hε)] with m hm
  simp only [G, ite_mul, zero_mul, sum_ite_eq', hi, mem_filter, hj, and_self, ite_true, ← mul_assoc] at hm
  rw [Real.dist_eq, sub_zero]
  exact hm.trans_lt (half_lt_self hε)

theorem sum_slices {F : ∀ m, ℤ → Cube (n m) → ℝ} (h : Match L F)
    (f g : ∀ m, Cube (n m) → ℝ)
    (hf : ∀ᶠ m in atTop, ∀ x j, lin (L.kr m) x = (j : ℤ) → F m j x = f m x)
    (hg : ∀ᶠ m in atTop, ∀ x, HasSum (fun l => F m (J L.p l) x) (g m x))
    {C : ℝ} (hb : ∀ᶠ m in atTop, ∀ j : ℤ,
      |L.onSlice m j (F m j) - k0 * Ex (F m j)| ≤ C * (1 / (1 + (j : ℝ) ^ 2))) :
    Tendsto (fun m => √(L.N m) * Ex (f m) - k0 * Ex (g m)) atTop (𝓝 0) := by
  let e := fun m l => L.onSlice m (J L.p l) (F m (J L.p l)) - k0 * Ex (F m (J L.p l))
  have ht : Tendsto (fun m => ∑' l, e m l) atTop (𝓝 (∑' _ : ℤ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence
      ((weight_summable.comp_injective (J_inj L.p)).mul_left C) (fun l => h _ (J_mod L.p l)) ?_
    filter_upwards [hb] with m hm l
    rw [Real.norm_eq_abs]
    exact hm _
  rw [tsum_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hf,hg] with m hm hn
  exact ((L.onSlice_sum m (F m) (f m) hm).sub ((Ex_hasSum hn).mul_left k0)).tsum_eq

end
end Halfspace.Noise.Round
