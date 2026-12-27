import Mathlib

/-! Independent statements in terms of the finite cube, its Walsh coefficients
and the arcsine. Both tie values are quantified. -/
namespace NoiseChallenge
open Real Finset
noncomputable section

def comparison (numerator r : ℝ) {n : ℕ} (a : Fin n → ℝ) (s b : ℝ) : Prop :=
  let f := fun x : Fin n → Bool =>
    let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
    if z = s then b else Real.sign (z - s)
  numerator / π * Real.arcsin r <
    ∑ A : Finset (Fin n), r ^ A.card *
      ((∑ x : Fin n → Bool, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2 ^ n) ^ 2

def nearStatement (upper : ℝ → Prop) (numerator : ℝ) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ ∀ r : ℝ, r₀ ≤ r → upper r →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∑ i, a i ^ 2) = 1 → comparison numerator r a s b

def fullStatement (upper : ℝ → Prop) (numerator : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → upper r →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ δ) → comparison numerator r a s b

def nearOne : Prop := nearStatement (fun r => r < 1) 2
def full : Prop := fullStatement (fun r => r < 1) 2

def nearAllowOne : Prop := nearStatement (fun r => r ≤ 1) 2
def fullAllowOne : Prop := fullStatement (fun r => r ≤ 1) 2
def nearThree : Prop := nearStatement (fun r => r < 1) 3
def fullThree : Prop := fullStatement (fun r => r < 1) 3

end
end NoiseChallenge
