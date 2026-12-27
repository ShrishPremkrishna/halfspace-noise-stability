import Noise.SmoothCut
import Noise.EndLoss
import Noise.EndFlip
import Noise.GaussTranslate

/-! The comparisons used in §5. We work with real cosine transforms. In the
variance correction the signed mask measure has a transform given by a sum
of products with one deletion. This lets us use the same second-derivative
bound for the correction and for the main term. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {N : ℕ} {n : ℕ → ℕ}

def pair (b u v : ℝ) := g ((u + v) / b) * g ((u - v) / b)
def slice (b v u : ℝ) := pair b u v - 1
def cosine (f : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, f x * cos (t * x)
def spec (b v : ℝ) := cosine (slice b v)

structure Band (b : ℝ) (a : ℝ → ℝ) : Prop where
  cont : Continuous a
  support : ∀ t, 1 / 50 < b * |t| → a t = 0
  int : Integrable a

def synth (a : ℝ → ℝ) (x : ℝ) := 1 / π * ∫ t in Set.Ioi (0 : ℝ), a t * cos (t * x)

/-- Task 37. -/
structure SliceBounds : Prop where
  loss : ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → ∀ v : ℝ,
    Integrable (slice b v) ∧ (∫ u : ℝ, |slice b v u|) ≤ C * (b + |v|)
  band : ∀ b : ℝ, 0 < b → ∀ v, Band b (spec b v)
  inversion : ∀ b : ℝ, 0 < b → ∀ u v, pair b u v = 1 + synth (spec b v) u

def unflipped (a : Fin N → ℝ) (I : Cube N) (i : Fin N) := if I i then 0 else a i
def q (a : Fin N → ℝ) (I : Cube N) := ∑ i, maskVec a I i ^ 2
def conditional (a : Fin N → ℝ) (I : Cube N) (b v : ℝ) :=
  Ex (fun x => pair b (lin (unflipped a I) x) v)

def average (a : Fin N → ℝ) (d : ℝ) (F : Cube N → ℝ → ℝ) :=
  ∑ I : Cube N, maskWeight d I * Ex (fun x => F I (lin (maskVec a I) x))

/-- Task 38. -/
structure MaskBounds : Prop where
  identity : ∀ {N} (a : Fin N → ℝ) (d b : ℝ),
    stab (1 - 2 * d ^ 2) (fun x => g (lin a x / b)) =
      average a d (fun I => conditional a I b)
  variance : ∀ {N} (a : Fin N → ℝ) (d : ℝ), (∑ i, a i ^ 2) = 1 →
    (∑ I, maskWeight d I * (q a I - d ^ 2) ^ 2) = d ^ 2 * (1 - d ^ 2) * ∑ i, a i ^ 4
  second : ∀ {N} (a : Fin N → ℝ) (d : ℝ), (∑ i, a i ^ 2) = 1 →
    sparseMean a d (fun v => v ^ 2) = d ^ 2

/-- Variance w, with j = 0 for the Gaussian and j = 2 for 2w times its
variance derivative. -/
def F (b w : ℝ) (j : ℕ) (v : ℝ) :=
  ∫ x : ℝ, pair b (√w * x) v * gd j x

def avgSpec (b w : ℝ) (j : ℕ) (t : ℝ) :=
  -(∫ x : ℝ, spec b (√w * x) t * gd j x)

def linearized (s : EndSeq n) (m : ℕ) (I : Cube (n m)) (v : ℝ) :=
  F (s.b m) (s.p m) 0 v -
    (q (s.a m) I - s.d m ^ 2) / (2 * s.p m) * F (s.b m) (s.p m) 2 v

/-- Task 39, including the quadratic remainder in the random variance. -/
def UnflippedComparison : Prop :=
  ∀ {n} (s : EndSeq n), s.Approx (fun m => stab (s.r m) (s.smooth cut m))
    (fun m => average (s.a m) (s.d m) (linearized s m))

/-- Gaussian multipliers needed for the variance expansion. -/
def gaussCF (w t : ℝ) := exp (-(w * t ^ 2) / 2)

structure VarianceFormulas : Prop where
  zero : ∀ b w : ℝ, 0 < b → 0 < w → ∀ v,
    F b w 0 v = 1 + 1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * gaussCF w t
  two : ∀ b w : ℝ, 0 < b → 0 < w → ∀ v,
    F b w 2 v = 1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * (-(w * t ^ 2) * gaussCF w t)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ b w v, |F b w 0 v| + |F b w 2 v| ≤ C

/-- Tasks 40 and 42. One derivative in the Fourier variable gives a
translated k times g, then integration by parts against the Gaussian
produces the second k. The limiting coefficient is 8 phi(0). -/
structure AveragedSpectrum : Prop where
  band : ∀ b w : ℝ, 0 < b → 0 < w → ∀ j : ℕ, j = 0 ∨ j = 2 → Band b (avgSpec b w j)
  zero : ∀ b w : ℝ, 0 < b → 0 < w → ∀ v,
    F b w 0 v = -1 + synth (avgSpec b w 0) v
  two : ∀ b w : ℝ, 0 < b → 0 < w → ∀ v,
    F b w 2 v = synth (avgSpec b w 2) v
  decay : ∃ C : ℝ, 0 < C ∧ ∀ b w : ℝ, 0 < b → 1 / 2 ≤ w →
    ∀ j : ℕ, j = 0 ∨ j = 2 → ∀ t : ℝ, |t ^ 2 * avgSpec b w j t| ≤ C
  limit : ∀ {n} (s : EndSeq n) (z : ℝ), 0 < z →
    Tendsto (fun m => (z / s.d m) ^ 2 * avgSpec (s.b m) (s.p m) 0 (z / s.d m))
      atTop (𝓝 (4 * k0))

def sparseF (s : EndSeq n) (m : ℕ) :=
  sparseMean (s.a m) (s.d m) (F (s.b m) (s.p m) 0)

def normalF (s : EndSeq n) (m : ℕ) :=
  Eg (fun x => F (s.b m) (s.p m) 0 (s.d m * x))

/-- Task 41. -/
def CovarianceComparison : Prop :=
  ∀ {n} (s : EndSeq n), s.Approx
    (fun m => average (s.a m) (s.d m) (linearized s m)) (sparseF s)

/-- Task 43. -/
def FlippedComparison : Prop :=
  ∀ {n} (s : EndSeq n), s.Approx (fun m => sparseF s m - normalF s m) s.mainTerm

/-- Task 44. -/
def GaussianComparison : Prop :=
  ∀ {n} (s : EndSeq n), s.Approx (normalF s) (fun m => G (s.r m))

end
end Halfspace.Noise.Smoothing
