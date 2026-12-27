import Noise.RoundSlices

/-! Tests depending on a bounded number of bits, adapted from Half.TieTools. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory Finset

variable {n : ℕ → ℕ}

/-- `h` is one of the functions for which the slices are known. -/
def Good (L : WeakLat n) (A : ∀ m, Finset (Fin (n m))) (h : ∀ m, Cube (n m) → ℝ) : Prop :=
  ∀ (j : ℤ), j % 2 = ((L.p : ℕ) : ℤ) → ∀ q : ∀ m, Cube (n m), Tendsto (fun m => slT L (fun _ => j) A q m (h m)) atTop (𝓝 0)

lemma WeakLat.const_small (L : WeakLat n) (j : ℤ) : Tendsto (fun m => ((fun _ => j) m : ℝ) / √(L.N m)) atTop (𝓝 0) := L.sqrtN_top.const_div_atTop _

lemma good_abs (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) :
    Good L A fun m x => |lin (v m) x| := fun j hj q => by
  simpa using slT_abs L v hv ho (fun _ => j) (fun _ => hj) (L.const_small j) (fun _ => 0) 0 (by simp) M A hA q

lemma good_id (L : WeakLat n) (v : ∀ m, Fin (n m) → ℝ) (hv : ∀ m, dot (v m) (v m) ≤ 1)
    (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0)) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) :
    Good L A fun m x => lin (v m) x := fun j hj q => by
  simpa using slT_id L v hv ho (fun _ => j) (fun _ => hj) (L.const_small j) (fun _ => 0) 0 (by simp) M A hA q

lemma slT_dep (L : WeakLat n) (j : ℤ) (A : ∀ m, Finset (Fin (n m))) (m : ℕ) (h F : Cube (n m) → ℝ) (hF : DepOn (A m) F) :
    √(L.N m) * Ex (fun x => h x * (F x * (if lin (L.kr m) x = j then 1 else 0))) - k0 * Ex (fun x => h x * F x)
      = ∑ T ∈ (A m).powerset, F (qT T) * slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ qT T else fun _ => true) m h := by
  have e1 : ∀ x, h x * (F x * (if lin (L.kr m) x = j then 1 else 0))
      = ∑ T ∈ (A m).powerset, F (qT T) * (h x * fixA (A m) (qT T) x * (if lin (L.kr m) x = j then 1 else 0)) := fun x => by
    nth_rw 1 [dep_expand hF x]
    rw [sum_mul, mul_sum]; exact sum_congr rfl fun T _ => by ring
  have e2 : ∀ x, h x * F x = ∑ T ∈ (A m).powerset, F (qT T) * (h x * fixA (A m) (qT T) x) := fun x => by
    nth_rw 1 [dep_expand hF x]
    rw [mul_sum]; exact sum_congr rfl fun T _ => by ring
  rw [Ex_congr e1, Ex_congr e2, Ex_sum, Ex_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ => ?_
  rw [Ex_mul_left, Ex_mul_left]
  simp only [slT, dite_true]; ring

/-- The slices of `h` times a function of `j` and the signs on `A`. -/
theorem slice_dep (L : WeakLat n) {A : ∀ m, Finset (Fin (n m))} {M : ℕ} (hA : ∀ m, (A m).card ≤ M) {h : ∀ m, Cube (n m) → ℝ} (hh : Good L A h)
    (R : ℕ) (K : ℝ) (F : ∀ m, ℤ → Cube (n m) → ℝ) (hF1 : ∀ m j x, |F m j x| ≤ K) (hF2 : ∀ m j, DepOn (A m) (F m j)) : ∀ ε > 0, ∀ᶠ m in atTop,
    |√(L.N m) * Ex (fun x => h m x * ∑ j ∈ Icc (-(R : ℤ)) R, F m j x * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => h m x * ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), F m j x)| ≤ ε := by
  intro ε hε
  have hK : 0 ≤ K := (abs_nonneg _).trans (hF1 0 0 fun _ => true)
  set δ := ε / ((2 * R + 1) * (2 ^ M * (K + 1))) with hδ
  have hδp : 0 < δ := by positivity
  have key : ∀ j ∈ Icc (-(R : ℤ)) R, ∀ᶠ m in atTop, j % 2 = ((L.p : ℕ) : ℤ) → ∀ q : Cube (n m),
      |slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q else fun _ => true) m (h m)| ≤ δ := fun j _ => by
    by_cases hj : j % 2 = ((L.p : ℕ) : ℤ)
    · have := eventually_forall_of_seq (α := fun m => Cube (n m))
        (fun m q => |slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q else fun _ => true) m (h m)| ≤ δ) fun q => by
          filter_upwards [(Metric.tendsto_nhds.1 (hh j hj q)) δ hδp] with m hm
          rw [Real.dist_eq, sub_zero] at hm
          have e : slT L (fun _ => j) A (fun m' => if e : m' = m then e ▸ q m else fun _ => true) m (h m) = slT L (fun _ => j) A q m (h m) := by
            simp only [slT, dite_true]
          rw [e]; exact hm.le
      exact this.mono fun m hm _ => hm
    · exact Eventually.of_forall fun m h => absurd h hj
  filter_upwards [(eventually_all_finset _).2 key] with m hm
  have hsplit : √(L.N m) * Ex (fun x => h m x * ∑ j ∈ Icc (-(R : ℤ)) R, F m j x * (if lin (L.kr m) x = j then 1 else 0))
      - k0 * Ex (fun x => h m x * ∑ j ∈ (Icc (-(R : ℤ)) R).filter (fun j => j % 2 = ((L.p : ℕ) : ℤ)), F m j x)
      = ∑ j ∈ Icc (-(R : ℤ)) R, (√(L.N m) * Ex (fun x => h m x * (F m j x * (if lin (L.kr m) x = j then 1 else 0)))
        - k0 * Ex (fun x => h m x * (if j % 2 = ((L.p : ℕ) : ℤ) then F m j x else 0))) := by
    simp only [sum_filter, mul_sum]
    rw [Ex_sum, Ex_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  rw [hsplit]
  have hterm : ∀ j ∈ Icc (-(R : ℤ)) R, |√(L.N m) * Ex (fun x => h m x * (F m j x * (if lin (L.kr m) x = j then 1 else 0)))
        - k0 * Ex (fun x => h m x * (if j % 2 = ((L.p : ℕ) : ℤ) then F m j x else 0))| ≤ 2 ^ M * (K + 1) * δ := fun j hj => by
    by_cases hp : j % 2 = ((L.p : ℕ) : ℤ)
    · simp only [hp, ite_true]
      rw [slT_dep L j A m (h m) (F m j) (hF2 m j)]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (K + 1) * δ) fun T _ => ?_).trans ?_)
      · rw [abs_mul]
        exact mul_le_mul ((hF1 m j _).trans (by linarith)) (hm j hj hp _) (abs_nonneg _) (by positivity)
      · rw [sum_const, card_powerset, nsmul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        push_cast
        exact pow_le_pow_right₀ (by norm_num) (hA m)
    · have h0 : ∀ x, lin (L.kr m) x ≠ j := fun x hx => by
        obtain ⟨l, h1, h2⟩ := lin_int (L.k m) x |> fun ⟨l, hl⟩ => (⟨(∑ i, L.k m i) + 2 * l, by rw [hl]; push_cast; ring, by omega⟩ :
          ∃ l : ℤ, lin (fun i => ((L.k m i : ℤ) : ℝ)) x = l ∧ l % 2 = (∑ i, L.k m i) % 2)
        have h3 : (l : ℝ) = j := h1.symm.trans hx
        have h4 : l = j := by exact_mod_cast h3
        have := L.par m
        rw [h4, this] at h2; exact hp h2
      simp only [h0, hp, ite_false, mul_zero, Ex_const, sub_zero, abs_zero]
      positivity
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans (le_of_eq ?_))
  rw [sum_const, Int.card_Icc, nsmul_eq_mul, hδ]
  have : (((R : ℤ) + 1 - -(R : ℤ)).toNat : ℝ) = 2 * R + 1 := by
    rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]; push_cast; ring
  rw [this]; field_simp

lemma good_one (L : WeakLat n) {M : ℕ} {A : ∀ m, Finset (Fin (n m))} (hA : ∀ m, (A m).card ≤ M) : Good L A fun _ _ => 1 := fun j hj q =>
  slT_one L (fun _ => 0) (by simp) (by simp) (fun _ => j) (fun _ => hj) (L.const_small j) M A hA q

end Halfspace.Noise.Round
