import Noise.RoundManySmooth

/-! Normal form and estimates for the exceptional signed pair. -/
namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} {d : Data s}

def PairData.comp (p : PairData d) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    PairData (d.comp φ hφ) where
  L := p.L.comp φ hφ
  w m := p.w (φ m)
  even := p.even
  eq m := p.eq (φ m)
  root := p.root.comp hφ.tendsto_atTop
  deficit m := p.deficit (φ m)
  η := p.η ∘ φ
  pos m := p.pos (φ m)
  zero := p.zero.comp hφ.tendsto_atTop
  near m := p.near (φ m)

/-- Keep the original coefficient for smooth tests. Only the sign on the
reference ties needs the orthogonal decomposition with coefficient t'. -/
structure PairForm (p : PairData d) where
  u : ∀ m, Fin (n m) → ℝ
  t : ℕ → ℝ
  b : ∀ m, Fin (n m) → ℝ
  t' : ℕ → ℝ
  small : ∀ m, p.η m ≤ 1 / 1000
  pair : ∀ m, IsPair (u m)
  pos : ∀ m, 0 < t m
  bound : ∀ m, t m ≤ 3/5
  err : ∀ m, dot (p.w m - t m • u m) (p.w m - t m • u m) ≤ (p.η m * t m)^2
  pos' : ∀ m, 0 < t' m
  bound' : ∀ m, t' m ≤ 3/5
  bk : ∀ m, dot (b m) (p.L.kr m) = 0
  bu : ∀ m, dot (b m) (u m) = 0
  scale : ∀ m, ∃ c : ℝ, 0 < c ∧ s.a m = c • (p.L.kr m + t' m • u m + b m)

theorem PairData.extract (p : PairData d) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ), Nonempty (PairForm (p.comp φ hφ)) := by
  have key : ∀ᶠ m in atTop, p.η m ≤ 1/1000 ∧ 3 ≤ p.L.N m ∧
      ∀ i, |p.L.kr m i| ≤ 1/4 * √(p.L.N m) :=
    (p.zero.eventually_le_const (by norm_num)).and
      ((p.L.N_top.eventually_ge_atTop 3).and (p.L.entry_small _ (by norm_num)))
  obtain ⟨φ,hφ,h⟩ := extraction_of_frequently_atTop key.frequently
  refine ⟨φ,hφ,?_⟩
  let r := p.comp φ hφ
  choose u t hu ht ht1 he using fun m => (r.near m).2
  have hs (m) : r.η m ≤ 1/1000 := (h m).1
  have proj (m) : ∃ (l t' : ℝ) (b : Fin (n (φ m)) → ℝ), 0 < l ∧
      r.L.kr m + r.w m = l • (r.L.kr m + t' • u m + b) ∧
      dot b (r.L.kr m) = 0 ∧ dot b (u m) = 0 ∧ 0 < t' ∧ t' ≤ 3/5 := by
    have hN : 3 ≤ r.L.N m := (h m).2.1
    have hk : 4 * dot (r.L.kr m) (u m) ^ 2 ≤ r.L.N m := by
      have ha : ∀ i, |r.L.kr m i| ≤ 1/4 * √(r.L.N m) := (h m).2.2
      have hb := pow_le_pow_left₀ (abs_nonneg _) ((hu m).abs_dot_le ha) 2
      rw [sq_abs, mul_pow, mul_pow, sq_sqrt (r.L.N_nonneg m)] at hb
      linarith
    rw [r.L.N_eq] at hN hk
    obtain ⟨l,t',b,hl,eq,hk,ho,h1,h2,_⟩ :=
      decomp_one _ _ _ (hu m).dot_self hN hk (r.pos m) (hs m) (ht m) (ht1 m) (he m)
    refine ⟨l,t',b,hl,?_,hk,ho,h1,h2⟩
    rw [← eq]; module
  choose l t' b hl eq hk ho hp hb using proj
  refine ⟨⟨u,t,b,t',hs,hu,ht,fun m => by linarith [ht1 m, hs m],he,hp,hb,hk,ho,?_⟩⟩
  intro m
  refine ⟨d.ρ (φ m) * l m, mul_pos (d.pos _) (hl m), ?_⟩
  change (s.comp φ hφ).a m = _ • (r.L.kr m + _ + _)
  rw [r.eq, eq, mul_smul]; rfl

namespace PairForm
variable {p : PairData d} (c : PairForm p)

def v (m : ℕ) := c.t m • c.u m
def z (m : ℕ) := hat (c.u m)
def y (m : ℕ) := hat (c.b m)
def target (m : ℕ) := (1 - 2*c.t m) / √2

lemma v_bound (m) : dot (c.v m) (c.v m) ≤ 1 := by
  rw [v, dot_smul_left, dot_smul_right, (c.pair m).dot_self]
  nlinarith [c.pos m, c.bound m]

lemma err_le (m) : dot (p.w m - c.v m) (p.w m - c.v m) ≤ p.η m ^ 2 := by
  refine (c.err m).trans (pow_le_pow_left₀ (mul_nonneg (p.pos m).le (c.pos m).le) ?_ 2)
  exact mul_le_of_le_one_right (p.pos m).le (by linarith [c.bound m])

lemma err_zero : Tendsto (fun m => dot (p.w m - c.v m) (p.w m - c.v m)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => dot_self_nonneg _) c.err_le (by simpa using p.zero.pow 2)

include c in
lemma w_bound (m) : dot (p.w m) (p.w m) ≤ 4 := by
  have h := c.err_le m
  have h' := dot_self_nonneg (p.w m - (2 : ℝ) • c.v m)
  rw [dot_sub_self] at h
  rw [dot_sub_self, dot_smul_left, dot_smul_right, dot_smul_right] at h'
  nlinarith [c.v_bound m, p.pos m, c.small m]

lemma deficit_bound (m) : d.deficit m ≤ 1/2 + c.target m ^ 2 + 3 * p.η m := by
  have hd : d.deficit m ≤ dot (p.w m) (p.w m) + 1 - dot (p.w m) (c.u m) := by
    rw [p.deficit, ← Ex_sq, ← Ex_lin_mul, ← Ex_const (n := n m) 1, ← Ex_add, ← Ex_sub]
    refine Ex_mono fun x => ?_
    have h := H_ge_abs (lin (p.w m) x)
    rw [H_zero_eq] at h
    rcases pair_vals (c.pair m) x with e|e|e <;> rw [e] <;>
      linarith [le_abs_self (lin (p.w m) x), neg_le_abs (lin (p.w m) x)]
  have he := c.err_le m
  have hh := (dot_cs (p.w m - c.v m) (c.u m)).trans
    (mul_le_mul_of_nonneg_right he (dot_self_nonneg _))
  rw [dot_sub_left, v, dot_smul_left, (c.pair m).dot_self] at hh
  rw [dot_sub_self, v, dot_smul_right, dot_smul_left, dot_smul_right,
    (c.pair m).dot_self] at he
  have h1 : |dot (p.w m) (c.u m) - c.t m * 2| ≤ 2 * p.η m := by
    apply le_of_sq_le_sq _ (by linarith [p.pos m])
    rw [sq_abs]; nlinarith
  have h2 : |2 * c.t m - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [c.pos m, c.bound m])
  have h3 := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at h3
  rw [target, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [(abs_le.mp h3).2, c.small m, p.pos m]

end PairForm
end
end Halfspace.Noise.Round
