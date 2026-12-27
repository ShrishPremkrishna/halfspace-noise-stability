import Noise.RoundInequality

/-! Interfaces for the exceptional configurations and assembly of the rounding argument. -/
namespace Halfspace.Noise.Round
open Real Filter Finset Topology

def ManyHalves : Prop :=
  ∀ {q : EndCut}, Inputs q → ∀ {n : ℕ → ℕ} {s : EndSeq n} (d : Data s)
    (A : ∀ m, Finset (Fin (n m))) (v : ∀ m, Fin (n m) → ℝ) (M : ℕ),
    (∀ m, IsHalf (A m) (v m)) → (∀ m, Even (A m).card) →
    (∀ m, 4 ≤ (A m).card) → (∀ m, (A m).card ≤ M) →
    Tendsto (fun m => dot (d.w m - v m) (d.w m - v m)) atTop (𝓝 0) → False

/-- The reference lattice in the pair case may differ from the original lattice by
one integer entry. The comparison scale and the continuous squared deficit are unchanged. -/
structure PairData {n : ℕ → ℕ} {s : EndSeq n} (d : Data s) where
  L : WeakLat n
  w : ∀ m, Fin (n m) → ℝ
  even : L.p = 0
  eq : ∀ m, s.a m = d.ρ m • (L.kr m + w m)
  root : Tendsto (fun m => √(L.N m) * d.ρ m) atTop (𝓝 1)
  deficit : ∀ m, d.deficit m = Ex (fun x => sd 0 (lin (w m) x) ^ 2)
  η : ℕ → ℝ
  pos : ∀ m, 0 < η m
  zero : Tendsto η atTop (𝓝 0)
  near : ∀ m, CaseI (η m) 0 (w m)

def PairCase : Prop :=
  ∀ {q : EndCut}, Inputs q → ∀ {n : ℕ → ℕ} {s : EndSeq n} (d : Data s), PairData d → False

/-- The alternative supplied by rounding and stability. -/
def HalfData {n : ℕ → ℕ} {s : EndSeq n} (d : Data s) : Prop :=
  ∃ (A : ∀ m, Finset (Fin (n m))) (v : ∀ m, Fin (n m) → ℝ) (M : ℕ),
    (∀ m, IsHalf (A m) (v m)) ∧ (∀ m, Even (A m).card) ∧
    (∀ m, 4 ≤ (A m).card) ∧ (∀ m, (A m).card ≤ M) ∧
    Tendsto (fun m => dot (d.w m - v m) (d.w m - v m)) atTop (𝓝 0)

def RegularCases : Prop :=
  ∀ {q : EndCut}, Inputs q → ∀ {n : ℕ → ℕ} {s : EndSeq n} (d : Data s),
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
      Nonempty (PairData (d.comp φ hφ)) ∨ HalfData (d.comp φ hφ)

theorem end_rounding_of_cases (many : ManyHalves) (pair : PairCase) (regular : RegularCases) :
    EndRounding := by
  intro _ q smooth cross proj n s
  have h : Inputs q := ⟨smooth, cross, proj⟩
  obtain ⟨φ, hφ, ⟨d⟩⟩ := h.select s
  obtain ⟨ψ, hψ, hpair | hmany⟩ := regular h d
  · exact pair h (d.comp ψ hψ) hpair.some
  · obtain ⟨A, v, M, hv, he, h4, hM, hz⟩ := hmany
    exact many h (d.comp ψ hψ) A v M hv he h4 hM hz

end Halfspace.Noise.Round
