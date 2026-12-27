import Mathlib

/-! Independent statement of the compact theorem. No part of the proof
or of the cube library is imported. The two controls each alter one parameter. -/
namespace NoiseChallenge
open Real Finset
noncomputable section

def statement (upper : ℝ → Prop) (numerator : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → upper R →
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ R →
    ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ δ) →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
      if z = s then b else Real.sign (z - s)
    numerator / π * Real.arcsin r <
      ∑ A : Finset (Fin n), r ^ A.card *
        ((∑ x : Fin n → Bool, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2 ^ n) ^ 2

def compact : Prop := statement (fun R => R < 1) 2
def allowOne : Prop := statement (fun R => R ≤ 1) 2
def threeOverPi : Prop := statement (fun R => R < 1) 3

end
end NoiseChallenge
