# Noise stability of halfspaces against the Gaussian limit of majority

Shrish Premkrishna

[Paper (PDF)](paper/noise.pdf) · [LaTeX source](paper/noise.tex) · [Lean](lean) · [Guide to the Lean statements](claims.md)

Flip each bit of a uniform point of {−1, 1}ⁿ independently with probability ε. How likely is it that a weighted majority changes?

**Theorem 1.1.** There is an absolute ε₀ > 0 such that for 0 < ε ≤ ε₀ every halfspace, with any weights, any threshold and either value on ties, changes with probability strictly less than (1/π) arccos(1 − 2ε). This is the limit for simple majorities, so the bound cannot be improved.

**Theorem 1.2.** There is an absolute δ > 0 such that the same is true for every 0 < ε < 1/2, if every normalized weight has absolute value at most δ.

In Fourier terms the bound is ∑ r^|A| f̂(A)² > (2/π) arcsin r, with r = 1 − 2ε. Gopi (2013, Conjecture 3) asked for the non-strict inequality for all halfspaces and 0 ≤ r ≤ 1. **These results leave open the case of a large weight at intermediate correlations.** The proofs give no values for ε₀ and δ.

**What was known.** For each fixed halfspace in odd dimension, Gopi (Corollary 5) proved the comparison with majority and its limit near r = 1. Shmalo ([Zenodo 24414132](https://doi.org/10.5281/zenodo.24414132)) proved the bound (2/π)√ε + C ε^(3/5) for 0 < ε ≤ 1/4 and characterized attainment of the sharp constant, answering Peres’ question. Schlesinger proved a bound with a different error term in Lean. For sufficiently small ε, Theorem 1.1 replaces the leading term and error by the exact majority limit (2/π) arcsin √ε on an interval independent of the halfspace and dimension.

**What is formal.** The main theorems are proved in Lean 4 with mathlib (`noise_near_one`, `regular_noise`, `homogeneous_estimate`, `regular_noise_compact`), with the three standard axioms and no extra assumptions. A second statement that uses only mathlib is in `lean/Noise/FinalChallenge.lean`. The clean build compiled 276 modules in 1,437 seconds on one core. On two runs nanoda 0.4.31 checked all 70,040 declarations exported for Theorems 1.1 and 1.2 without errors. The con-leche checker bundled with Lean 4.37.0-rc2 accepted 67,695 declarations in verified mode and matched both statements. In trusted mode it rejected the control with 3/π in place of 2/π at the first target, `NoiseChallenge.verifiedNearOne`.

**Provenance.** AI systems found the proofs, wrote the Lean formalization, searched the literature and wrote the paper (Anthropic Claude and OpenAI Codex). No person has checked the arguments.

## Reproduce the checks

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and manifest pin Lean and mathlib to v4.37.0-rc2. In a fresh checkout run

```bash
cd lean
lake exe cache get
JOBS=1 python3 build.py
```

This builds all modules in `Noise` and their imports, including the part of the earlier [paper on ties and large coefficients](https://github.com/ShrishPremkrishna/halfspace-ties) used here. References to `NearOne.md` in comments refer to an earlier account of the argument in Section 4. [FinalCheck](lean/Noise/FinalCheck.lean) checks the independent statements and their axiom dependencies. [FinalControls](lean/Noise/FinalControls.lean) proves that both statements fail if the endpoint r = 1 is included or if 3/π replaces 2/π.

From the repository root, `make pdf` uses latexmk and pdfLaTeX to build the paper. `make check` looks up declaration names in the modules cited in [the index](claims.md). This source check uses Python only. The kernel proofs require the Lean build above.

## Independent checks

The two external checkers read the dependencies of `NoiseChallenge.verifiedNearOne` and `NoiseChallenge.verifiedFull`, exported together from `Noise.FinalCheck` by lean4export 3.1.0. The proof export was 661,580,551 bytes (SHA-256 `c569e073225b8fe1b13d94699edde13247b090b7152a257f6a95e80c06ca0c87`). The declaration counts above are those reported by each program.

For the comparison, the independent target used the definitions in `Noise/FinalChallenge.lean` with the two statements as obligations, in a separate environment. The proof imports no such obligations. The verified comparison took about 43 seconds on one worker. The control changed the numerator from 2 to 3 in the definitions of both `nearOne` and `full`. The checker stopped at the first mismatch after 41.6 seconds. The two mathematical refutations are in `Noise/FinalControls.lean`.

The [paper](LICENSE-PAPER.txt) is licensed under CC BY 4.0 and the [Lean development](lean/LICENSE) under the MIT License.
