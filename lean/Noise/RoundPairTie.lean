import Noise.RoundPairRef

/-! Strictness on the simultaneous zero slice supplies the second test. -/
namespace Halfspace.Noise.Round.PairForm
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} {d : Data s} {p : PairData d} (c : PairForm p)

def tied (m : ℕ) (x : Cube (n m)) : ℝ := if lin (c.u m) x = 0 then 1 else 0

lemma tied_mean (m : ℕ) : Ex (c.tied m) = 1/2 := by
  have e (x) : c.tied m x = 1 - lin (c.u m) x * lin (c.u m) x / 4 := by
    unfold tied
    rcases pair_vals (c.pair m) x with h|h|h <;> rw [h] <;> norm_num
  rw [Ex_congr e, Ex_sub, Ex_const, Ex_div, Ex_lin_mul, (c.pair m).dot_self]
  norm_num

lemma ties (f : ∀ m, Cube (n m) → ℝ)
    (hf : ∀ A : ∀ m, Finset (Fin (n m)), (∀ m, (A m).card ≤ 2) → Good p.L A f) :
    Tendsto (fun m => p.L.onSlice m 0 (fun x => f m x * c.tied m x) -
      k0 * Ex (fun x => f m x * c.tied m x)) atTop (𝓝 0) := by
  choose A hA hs using fun m => pair_support (c.pair m)
  exact match_dep p.L hA (hf A hA) (fun m _ => c.tied m) (K := 1)
    (fun _ _ _ => by unfold tied; split_ifs <;> simp)
    (fun m _ x y h => by unfold tied; rw [lin_dep (hs m) h]) 0 (by simp [p.even])

lemma strict (m : ℕ) (x : Cube (n m)) :
    lin (p.L.kr m + c.t' m • c.u m + c.b m) x ≠ 0 := by
  obtain ⟨_,_,eq⟩ := c.scale m
  have h := s.strict m x
  rw [eq, lin_smul] at h
  exact right_ne_zero_of_mul h

lemma b_ne : ∀ᶠ m in atTop, c.b m ≠ 0 := by
  have h := c.ties (fun _ _ => 1) (fun _ hA => good_one p.L hA)
  simp only [one_mul, c.tied_mean] at h
  filter_upwards [h.eventually (lt_mem_nhds (show -k0/2 < 0 by linarith [k0_pos]))] with m hm
  intro hb
  have e (x) : c.tied m x * (if lin (p.L.kr m) x = ((0 : ℤ) : ℝ) then 1 else 0) = 0 := by
    unfold tied
    rw [Int.cast_zero]
    split_ifs with hu hk
    · exact (c.strict m x (by rw [hb, add_zero, lin_add, lin_smul, hk, hu]; ring)).elim
    all_goals simp
  simp only [WeakLat.onSlice, e, Ex_const, mul_zero] at hm
  linarith

lemma y_test : s.Test c.y :=
  ⟨tendsto_const_nhds.congr' (c.b_ne.mono fun _ hb => (hat_self hb).symm), c.y_a⟩

lemma orth : Tendsto (fun m => dot (c.z m) (c.y m)) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr fun m => ?_
  rw [dot_comm, y, z, hat_dot, hat, dot_smul_right, c.bu, mul_zero, mul_zero]

lemma tie_point (m) (hb : c.b m ≠ 0) (x : Cube (n m)) :
    Real.sign (lin (p.L.kr m + c.v m) x) * lin (c.y m) x +
      |lin (c.y m) x| * c.tied m x * (if lin (p.L.kr m) x = ((0 : ℤ) : ℝ) then 1 else 0)
      ≤ s.f m x * lin (c.y m) x := by
  obtain ⟨l,hl,he⟩ := lin_int' (p.L.k m) x
  change lin (p.L.kr m) x = (l : ℝ) at hl
  rw [p.L.par m, p.even] at he
  have h0 : l % 2 = 0 := he
  have hs : Real.sign (lin (p.L.kr m + c.v m) x) =
      Real.sign (lin (p.L.kr m + c.t' m • c.u m) x) := by
    rw [v, lin_add, lin_add, lin_smul, lin_smul, hl,
      sign_shift h0 (c.pos m) (c.bound m) (pair_vals (c.pair m) x),
      sign_shift h0 (c.pos' m) (c.bound' m) (pair_vals (c.pair m) x)]
  obtain ⟨_,hp,eq⟩ := c.scale m
  rw [hs, EndSeq.f, EndSeq.S, eq, lin_smul, sign_smul hp]
  refine le_trans (add_le_add le_rfl ?_) (tie_hat _ hb x (c.strict m x))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  unfold tied
  rw [Int.cast_zero]
  split_ifs with hu hk ht
  all_goals norm_num
  exact ht (by rw [lin_add, lin_smul, hu, hk]; ring) |>.elim

lemma y_lower (q : EndCut) : ∀ᶠ m in atTop, 1/10 ≤ d.pr q c.y m := by
  have h := c.ties (fun m x => |lin (c.y m) x|) (fun _ hA =>
    good_abs p.L c.y (fun _ => hat_self_le _) c.y_orth hA)
  have hκ := k0_pos
  have hε : -k0/40 < 0 := by linarith
  filter_upwards [c.b_ne, (c.y_ref q).eventually (le_mem_nhds hε),
    h.eventually (le_mem_nhds hε), p.root.eventually_le_const (show (1 : ℝ) < 2 by norm_num),
    p.L.N_pos] with m hb h1 h2 hr hn
  have hlo : 1/4 ≤ Ex (fun x => |lin (c.y m) x| * c.tied m x) := by
    refine le_trans ?_ (pair_lower _ (c.pair m) (c.y m) (hat_self hb)
      (by rw [y, hat_dot, c.bu, mul_zero]))
    have hs : √2 ≤ 2 := by rw [sqrt_le_left (by norm_num)]; norm_num
    gcongr
    linarith
  have h3 := mul_le_mul_of_nonneg_left hlo hκ.le
  have h4 : c.ref q c.y m + Ex (fun x => |lin (c.y m) x| * c.tied m x *
      (if lin (p.L.kr m) x = ((0 : ℤ) : ℝ) then 1 else 0)) ≤ s.proj q c.y m := by
    rw [ref, ← Ex_add]
    refine Ex_mono fun x => ?_
    unfold EndSeq.res
    linarith only [c.tie_point m hb x]
  rw [WeakLat.onSlice] at h2
  have hh := mul_le_mul_of_nonneg_left h4 (sqrt_nonneg (p.L.N m))
  rw [mul_add] at hh
  have h5 : k0 / 5 ≤ √(p.L.N m) * s.proj q c.y m := by
    have h6 := le_trans (add_le_add h1 (le_sub_iff_add_le.mp h2)) hh
    linarith only [h6, h3]
  rw [Data.pr, le_div_iff₀ (mul_pos hκ (d.pos m))]
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hn)
  linarith only [h5, mul_le_mul_of_nonneg_left hr hκ.le]

end
end Halfspace.Noise.Round.PairForm
