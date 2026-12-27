import Noise.GaussSpec
import Noise.Resample

/-! Interfaces for the correlation-one limit. Every estimate is on a sequence of
finite cubes of arbitrary dimensions. All constants inside EndEstimates are
uniform in the cube and the center of the interval. -/

namespace Halfspace.Noise
open Real Finset MeasureTheory Filter Topology
noncomputable section

variable {N : ℕ}

def endLoss (a : Fin N → ℝ) (d : ℝ) :=
  ∑ i, a i ^ 2 * min 1 (a i ^ 2 / d ^ 2)

def endMass (a : Fin N → ℝ) (c : ℝ) :=
  ∑ i ∈ univ.filter (fun i => |a i| ≤ c), a i ^ 2

def R4 (y : ℝ) := cos y - 1 + y ^ 2 / 2

def endJ (a : Fin N → ℝ) (d z : ℝ) :=
  d ^ 2 * ∑ i, R4 (z * a i / d)

/-- The mask is true on flipped coordinates. -/
def maskWeight (d : ℝ) (I : Cube N) : ℝ :=
  ∏ i, if I i then d ^ 2 else 1 - d ^ 2

def maskVec (a : Fin N → ℝ) (I : Cube N) (i : Fin N) :=
  if I i then a i else 0

def sparseMean (a : Fin N → ℝ) (d : ℝ) (F : ℝ → ℝ) :=
  ∑ I : Cube N, maskWeight d I * Ex (fun x => F (lin (maskVec a I) x))

/-- Section 4 after strictification and the odd lift. No relation between
the rates of convergence of d and the loss is imposed. -/
structure EndSeq (n : ℕ → ℕ) where
  a : ∀ m, Fin (n m) → ℝ
  h : ℕ → ℝ
  d : ℕ → ℝ
  unit : ∀ m, ∑ i, a m i ^ 2 = 1
  strict : ∀ m x, lin (a m) x ≠ 0
  h_pos : ∀ m, 0 < h m
  le : ∀ m i, |a m i| ≤ h m
  h_zero : Tendsto h atTop (𝓝 0)
  d_pos : ∀ m, 0 < d m
  r_pos : ∀ m, 0 < 1 - 2 * d m ^ 2
  d_zero : Tendsto d atTop (𝓝 0)
  loss_pos : ∀ m, 0 < endLoss (a m) (d m)
  loss_zero : Tendsto (fun m => endLoss (a m) (d m)) atTop (𝓝 0)
  fail : ∀ m, stab (1 - 2 * d m ^ 2) (fun x => Real.sign (lin (a m) x)) ≤
    G (1 - 2 * d m ^ 2)

variable {n : ℕ → ℕ}

namespace EndSeq
variable (s : EndSeq n)

def r (m : ℕ) := 1 - 2 * s.d m ^ 2
def p (m : ℕ) := 1 - s.d m ^ 2
def ell (m : ℕ) := endLoss (s.a m) (s.d m)
def b (m : ℕ) := s.d m * √(s.ell m)
def scale (m : ℕ) := s.d m * s.ell m
def β (m : ℕ) := ∑ i, s.a m i ^ 4
def lightCut (m : ℕ) := s.d m * √(√(s.ell m))
def light (m : ℕ) := univ.filter (fun i => |s.a m i| ≤ s.lightCut m)
def L (m : ℕ) := ∑ i ∈ s.light m, s.a m i ^ 4
def S (m : ℕ) := lin (s.a m)
def f (m : ℕ) (x : Cube (n m)) := Real.sign (s.S m x)

theorem ell_pos (m : ℕ) : 0 < s.ell m := s.loss_pos m
theorem ell_zero : Tendsto s.ell atTop (𝓝 0) := s.loss_zero
theorem b_pos (m : ℕ) : 0 < s.b m := mul_pos (s.d_pos m) (sqrt_pos.mpr (s.ell_pos m))
theorem scale_pos (m : ℕ) : 0 < s.scale m := mul_pos (s.d_pos m) (s.ell_pos m)

def comp (φ : ℕ → ℕ) (hφ : StrictMono φ) : EndSeq (fun m => n (φ m)) where
  a m := s.a (φ m)
  h m := s.h (φ m)
  d m := s.d (φ m)
  unit m := s.unit (φ m)
  strict m := s.strict (φ m)
  h_pos m := s.h_pos (φ m)
  le m := s.le (φ m)
  h_zero := s.h_zero.comp hφ.tendsto_atTop
  d_pos m := s.d_pos (φ m)
  r_pos m := s.r_pos (φ m)
  d_zero := s.d_zero.comp hφ.tendsto_atTop
  loss_pos m := s.loss_pos (φ m)
  loss_zero := s.loss_zero.comp hφ.tendsto_atTop
  fail m := s.fail (φ m)

/-- Equality and one-sided comparison up to o(d ℓ), respectively. -/
def Approx (u v : ℕ → ℝ) : Prop :=
  Tendsto (fun m => (u m - v m) / s.scale m) atTop (𝓝 0)

def Lower (u v : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, v m - ε * s.scale m ≤ u m

structure Split : Prop where
  beta_le : ∀ m, s.β m ≤ (s.d m ^ 2 + s.h m ^ 2) * s.ell m
  beta_small : Tendsto (fun m => s.β m / s.ell m) atTop (𝓝 0)
  L_le : ∀ m, s.L m ≤ s.b m ^ 2
  small_mass : ∀ m, 3 / 4 - s.ell m ≤ endMass (s.a m) (2 * s.b m)
  light_mass : ∀ m, 1 - √(s.ell m) - s.ell m ≤ endMass (s.a m) (s.lightCut m)

end EndSeq

def EndRigidity : Prop := CompactGoal → ¬ FullGoal → ∃ n, Nonempty (EndSeq n)

/-- Tasks 31–34. The narrow sparse estimates apply also after deleting one
coordinate by setting it to zero. The tilted estimates at c = b,d allow
any bounded-norm linear form, including zero. -/
structure EndEstimates : Prop where
  split : ∀ {n} (s : EndSeq n), s.Split
  remainder : ∃ c : ℝ, 0 < c ∧ ∀ y : ℝ, c * min (y ^ 2) (y ^ 4) ≤ R4 y
  sparse_cos : ∀ {N} (a : Fin N → ℝ) (d t : ℝ),
    sparseMean a d (fun x => cos (t * x)) = ∏ i, (1 - d ^ 2 * (1 - cos (t * a i)))
  tilted : ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ {N} (a v : Fin N → ℝ) (c y : ℝ), 0 < c → 1 / 2 ≤ endMass a (2 * c) →
    dot v v ≤ M →
    Ex (fun x => exp |lin v x| / (1 + |(lin a x - y) / c| ^ 2)) ≤ C * c
  sparse : ∃ C : ℝ, 0 < C ∧ ∀ {N} (a : Fin N → ℝ) (d c y : ℝ),
    0 < d → d ^ 2 ≤ 1 / 2 → 0 < c → 1 / 2 ≤ endMass a (2 * c) →
    sparseMean a d (fun x => 1 / (1 + |(x - y) / c| ^ 2)) ≤ C * (c / d)

/-- Shared data supplied by tasks 35–36. g is the smoothed sign at unit
scale. The last two spectral identities use angular frequency. -/
structure EndCut where
  g : ℝ → ℝ
  ψ : ℝ → ℝ
  k : ℝ → ℝ
  odd : ∀ x, g (-x) = -g x
  lip : ∃ C : ℝ, 0 < C ∧ Lip g C
  deriv : ∀ x, HasDerivAt g (2 * k x) x
  tail : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ x, |Real.sign x - g x| * (1 + |x| ^ j) ≤ C
  moment : (∫ x : ℝ, x * (Real.sign x - g x)) = 0
  continuous : Continuous ψ
  near : ∀ᶠ x in 𝓝 (0 : ℝ), ψ x = 1
  support : ∀ t, 1 / 100 ≤ |t| → ψ t = 0
  sine : ∀ b : ℝ, 0 < b → ∀ x : ℝ,
    g (x / b) = 2 / π * ∫ t in Set.Ioi (0 : ℝ), ψ (b * t) * sin (t * x) / t
  k_cont : Continuous k
  k_tail : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x, |k x| * (1 + |x| ^ j) ≤ C
  k_mass : (∫ x : ℝ, k x) = 1
  k_first : (∫ x : ℝ, x * k x) = 0
  spectrum : ∀ t : ℝ, 1 / 100 < |t| →
    (∫ x : ℝ, (k x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0
  spectrum_first : ∀ t : ℝ, 1 / 100 < |t| →
    (∫ x : ℝ, (↑(x * k x) : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0

namespace EndSeq
variable (s : EndSeq n)

def smooth (q : EndCut) (m : ℕ) (x : Cube (n m)) := q.g (s.S m x / s.b m)
def res (q : EndCut) (m : ℕ) (x : Cube (n m)) := s.f m x - s.smooth q m x
def gain (q : EndCut) (m : ℕ) := stab (s.r m) (s.smooth q m) - G (s.r m)
def mainTerm (m : ℕ) := 2 * k0 * (2 / π) * s.d m *
  ∫ z in Set.Ioi (0 : ℝ), exp (-z ^ 2 / 2) * endJ (s.a m) (s.d m) z / z ^ 2
def cross (q : EndCut) (m : ℕ) :=
  2 * Ex (fun x => s.res q m x * T (s.r m) (s.smooth q m) x)
def energy (q : EndCut) (m : ℕ) := stab (s.r m) (s.res q m)
def proj (q : EndCut) (v : ∀ m, Fin (n m) → ℝ) (m : ℕ) :=
  Ex (fun x => s.res q m x * lin (v m) x)

def Test (v : ∀ m, Fin (n m) → ℝ) : Prop :=
  Tendsto (fun m => dot (v m) (v m)) atTop (𝓝 1) ∧
  Tendsto (fun m => dot (v m) (s.a m)) atTop (𝓝 0)

theorem decomp (q : EndCut) (m : ℕ) :
    stab (s.r m) (s.f m) - G (s.r m) = s.gain q m + s.cross q m + s.energy q m := by
  have add (r : ℝ) (f g : Cube (n m) → ℝ) :
      stab r (fun x => f x + g x) = stab r f +
        2 * Ex (fun x => g x * T r f x) + stab r g := by
    have e (u : Cube (n m) → ℝ) : stab r u = Ex (fun x => u x * T r u x) :=
      stab_eq_kernel _ _
    have a := T_adj r f g
    simp only [e, T_add, mul_add, add_mul, Ex_add]
    rw [a, Ex_congr (fun x => mul_comm (T r f x) (g x))]
    ring
  have e := add (s.r m) (s.smooth q m) (s.res q m)
  have h : (fun x => s.smooth q m x + s.res q m x) = s.f m := by
    funext x
    rw [res, add_sub_cancel]
  rw [h] at e
  unfold gain cross energy
  rw [e]
  ring

end EndSeq

structure SmoothBounds (q : EndCut) : Prop where
  expansion : ∀ {n} (s : EndSeq n), s.Approx (s.gain q) s.mainTerm
  saving : ∃ c : ℝ, 0 < c ∧ ∀ {n} (s : EndSeq n),
    s.Lower (s.gain q) (fun m => c * s.scale m)
  light : ∀ {n} (s : EndSeq n),
    s.Lower (s.gain q) (fun m => (2 / π) * s.L m / (12 * s.d m))

def EndSmooth : Prop := EndEstimates → ∃ q : EndCut, SmoothBounds q

def EndCross : Prop := EndEstimates → ∀ (q : EndCut) {n} (s : EndSeq n),
  s.Approx (s.cross q) (fun m => k0 / s.d m * Ex (fun x => s.res q m x * s.S m x))

structure Projections (q : EndCut) : Prop where
  one : ∀ {n} (s : EndSeq n) (v : ∀ m, Fin (n m) → ℝ), s.Test v →
    s.Lower (s.energy q) (fun m => s.proj q v m ^ 2 / (2 * s.d m))
  two : ∀ {n} (s : EndSeq n) (v w : ∀ m, Fin (n m) → ℝ), s.Test v → s.Test w →
    Tendsto (fun m => dot (v m) (w m)) atTop (𝓝 0) →
    s.Lower (s.energy q) (fun m => (s.proj q v m ^ 2 + s.proj q w m ^ 2) / (2 * s.d m))

def EndProjections : Prop := EndEstimates → ∀ q : EndCut, Projections q

/-- All estimates remain available after arbitrary further subsequences. -/
def EndRounding : Prop := EndEstimates → ∀ q : EndCut, SmoothBounds q →
  (∀ {n} (s : EndSeq n),
    s.Approx (s.cross q) (fun m => k0 / s.d m * Ex (fun x => s.res q m x * s.S m x))) →
  Projections q → ∀ {n}, EndSeq n → False

theorem full_of_endpoint (compact : CompactGoal) (rigid : EndRigidity)
    (est : EndEstimates) (smooth : EndSmooth) (cross : EndCross)
    (proj : EndProjections) (rounding : EndRounding) : FullGoal := by
  by_contra h
  obtain ⟨n, ⟨s⟩⟩ := rigid compact h
  obtain ⟨q, hq⟩ := smooth est
  exact rounding est q hq (cross est q) (proj est q) s

end
end Halfspace.Noise
