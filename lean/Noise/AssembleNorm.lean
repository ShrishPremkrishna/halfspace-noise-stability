import Noise.AssembleTests

/-! The squared test and the fourth order correction for its expectation. -/
namespace Halfspace.Noise
open Real
noncomputable section
variable {C t : ℝ}

private def qSq (t s x : ℝ) := H t s x ^ 2
private def qSq1 (t s x : ℝ) := 2 * H t s x * iteratedDeriv 1 (H t s) x
private def qSq2 (t s x : ℝ) :=
  2 * (iteratedDeriv 1 (H t s) x)^2 + 2 * H t s x * iteratedDeriv 2 (H t s) x
private def qSq3 (t s x : ℝ) :=
  6 * iteratedDeriv 1 (H t s) x * iteratedDeriv 2 (H t s) x +
  2 * H t s x * iteratedDeriv 3 (H t s) x

private lemma H_first (t s x : ℝ) : HasDerivAt (H t s) (iteratedDeriv 1 (H t s) x) x := by
  simpa only [iteratedDeriv_zero] using H_iter_deriv t s 0 x

private lemma sq_first (t s x : ℝ) : HasDerivAt (qSq t s) (qSq1 t s x) x := by
  refine ((H_first t s x).pow 2).congr_deriv ?_
  simp [qSq1]

private lemma sq_second (t s x : ℝ) : HasDerivAt (qSq1 t s) (qSq2 t s x) x := by
  refine (((H_first t s x).const_mul 2).mul (H_iter_deriv t s 1 x)).congr_deriv ?_
  unfold qSq2
  ring

private lemma sq_third (t s x : ℝ) : HasDerivAt (qSq2 t s) (qSq3 t s x) x := by
  refine ((((H_iter_deriv t s 1 x).pow 2).const_mul 2).add
    (((H_first t s x).const_mul 2).mul (H_iter_deriv t s 2 x))).congr_deriv ?_
  unfold qSq3
  simp only [Nat.cast_ofNat]
  ring

lemma JetBound.norm_lip (h : JetBound C t) (s : ℝ) : Lip (fun x => H t s x ^ 2) (2 * (C*t)) := by
  change Lip (qSq t s) _
  refine Lip.of_deriv (fun x => (sq_first t s x).differentiableAt) (fun x => ?_)
  rw [(sq_first t s x).deriv, qSq1, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := H_bound t s x
  have hv := h.first s x
  calc
    _ ≤ 2 * 1 * (C*t) := by gcongr
    _ = _ := by ring

lemma JetBound.norm_test (h : JetBound C t) :
    SteinTest (fun x => H t 0 x ^ 2) (2 * (C*t)) ((6*C^2+2*C)*t^3) := by
  have hC := h.pos
  have ht := h.lo
  have e : deriv (qSq t 0) = qSq1 t 0 := funext fun x => (sq_first t 0 x).deriv
  have e2 : d2 (qSq t 0) = qSq2 t 0 := by
    rw [d2, e]; exact funext fun x => (sq_second t 0 x).deriv
  change SteinTest (qSq t 0) _ _
  refine ⟨by positivity, by positivity, h.norm_lip _, ?_,
    (fun x => (sq_first t 0 x).differentiableAt), ?_, ?_, ?_⟩
  · intro x; rw [qSq, qSq, H_negate, neg_sq]
  · rw [e]; exact fun x => (sq_second t 0 x).differentiableAt
  · rw [e2]; exact continuous_iff_continuousAt.mpr fun x => (sq_third t 0 x).continuousAt
  · intro x _
    rw [d3, e2, (sq_third t 0 x).deriv]
    refine ⟨(sq_third t 0 x).differentiableAt, (abs_add_le _ _).trans ?_⟩
    simp only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 6), abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h1 := h.first 0 x
    have h2 := h.jet 0 x 2 (by decide) (by decide)
    have h3 := h.jet 0 x 3 (by decide) (by decide)
    have h0 := H_bound t 0 x
    calc
      _ ≤ 6 * (C*t) * (C*t^2) + 2 * 1 * (C*t^3) := by gcongr
      _ = _ := by ring

def normCoeff (r : ℝ) := (2 / π) * r^2 * (shiftScale r ^ 3 + 3 * shiftScale r) / 6

lemma norm_estimate (hn : GaussNorm) (hc : GaussCoefficients)
    (h : JetBound C t) (ht : t < 1) {n : ℕ} (u : Fin n → ℝ) (hu : ∑ i, u i^2 = 1)
    {m : ℝ} (hm : 0 ≤ m) (hm' : ∀ i, |u i| ≤ m) :
    |Ex (fun x => H t 0 (lin u x)^2) - G (t^2) - mass4 u * normCoeff (t^2)| ≤
      10^5 * ((6*C^2+2*C)*t^3) * m * mass4 u := by
  have e := stein_corrected n u m hu hm hm' _ _ _ h.norm_test
  have en := hn t h.lo ht
  unfold normCurve at en
  rw [en, hc.2 t h.lo ht] at e
  refine le_trans (le_of_eq (congrArg abs ?_)) e
  unfold normCoeff mass4
  ring

end
end Halfspace.Noise
