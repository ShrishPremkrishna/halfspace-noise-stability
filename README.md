# Noise stability of halfspaces against the Gaussian limit of majority

Shrish Premkrishna

[Paper (PDF)](paper/noise.pdf) · [LaTeX source](paper/noise.tex) · [Lean](lean) · [Guide to the Lean statements](claims.md)

Flip each bit of a uniform point of {−1, 1}ⁿ independently with probability ε. How likely is it that a weighted majority changes?

**Theorem 1.1.** There is an absolute ε₀ > 0 such that for 0 < ε ≤ ε₀ every halfspace, with any unit normal, any threshold and either value on ties, changes with probability strictly less than (1/π) arccos(1 − 2ε). The known limit for simple majorities gives sharpness (Gopi, Proposition 5, and [Liew and Schlesinger’s Lean proof](https://github.com/cslib-community/cslib-frontier/blob/2e1b8e09fbcab1a5440d0aff7ee005c3b2e85478/CslibFrontier/Foundations/BooleanAnalysis/MajorityStability.lean#L637-L639)). We cite that limit here.

**Theorem 1.2.** There is an absolute δ > 0 such that the same is true for every 0 < ε < 1/2, if every normalized weight has absolute value at most δ.

In Fourier terms the bound is ∑ r^|A| f̂(A)² > (2/π) arcsin r, with r = 1 − 2ε. Gopi (2013, Conjecture 3) asked for the non-strict inequality for all halfspaces and 0 ≤ r ≤ 1. **These results do not settle the comparison throughout 0 < r < r₀ for halfspaces with a normalized weight of magnitude greater than δ**, where r₀ = 1 − 2ε₀. At r = 1/2 the comparison, stated for unbiased halfspaces in odd dimension by [Kamath, Kumar and Manurangsi, Conjecture 1](https://arxiv.org/abs/2604.06590), is proved for every halfspace in [Noise stability of halfspaces at correlation one half](https://github.com/ShrishPremkrishna/halfspace-noise-half). The proofs give no values for ε₀ and δ.

**What was known.** For each fixed halfspace in odd dimension, Gopi (Corollary 5) proved the comparison with majority and its limit near r = 1. Shmalo ([Zenodo 24414132](https://doi.org/10.5281/zenodo.24414132)) proved the bound (2/π)√ε + C ε^(3/5) for 0 < ε ≤ 1/4 and characterized attainment of the sharp constant, answering Peres’ question. Schlesinger proved a bound with a different error term in Lean. For sufficiently small ε, Theorem 1.1 replaces the leading term and error by the exact majority limit (2/π) arcsin √ε on an interval independent of the halfspace and dimension.

**What is formal.** The main theorems are proved in Lean 4 with mathlib (`noise_near_one`, `regular_noise`, `homogeneous_estimate`, `regular_noise_compact`), with the three standard axioms and no extra assumptions. A second statement that uses only mathlib is in `lean/Noise/FinalChallenge.lean`. [FlipProbability](lean/Noise/FlipProbability.lean) proves both probability bounds from the stability comparisons, using the product law for independent flips.

**Provenance.** AI systems found the proofs, wrote the Lean formalization, searched the literature and wrote the paper (Anthropic Claude and OpenAI Codex). No person has checked the arguments.

## Reproduce the checks

Use Bash, Python 3.10 or later, Git and [elan](https://github.com/leanprover/elan) in its default location. The toolchain and manifest pin Lean and mathlib to v4.37.0-rc2. In a fresh checkout run

```bash
git clone https://github.com/ShrishPremkrishna/halfspace-noise-stability.git
cd halfspace-noise-stability/lean
lake exe cache get
JOBS=1 python3 build.py
```

This builds all modules in `Noise` and their imports, including the part of the earlier [paper on ties and large coefficients](https://github.com/ShrishPremkrishna/halfspace-ties) used here. References to `NearOne.md` in comments refer to an earlier account of the argument in Section 4. [FinalCheck](lean/Noise/FinalCheck.lean) checks the independent statements and their axiom dependencies. [FinalControls](lean/Noise/FinalControls.lean) proves that both statements fail if the endpoint r = 1 is included or if 3/π replaces 2/π.

[audit-compact.txt](lean/audit-compact.txt) records the output of `Noise/AssembleAudit.lean` for the compact-correlation argument. From the repository root, `make pdf` uses latexmk and pdfLaTeX to build the paper. `make check` looks up declaration names in the modules cited in [the index](claims.md). This source check uses Python only. The kernel proofs require the Lean build above.

## Independent checks

A clean build of all 277 project modules used by the noise development took 859 seconds on one core. Nanoda 0.4.31 checked 70,083 declarations without errors, allowing only the three standard axioms. The streamed check took 111.80 seconds including export.

The proof export from `Noise.FlipProbability` includes Theorems 1.1 and 1.2, their independent statements with proofs, both flip-probability bounds, the two parts of Theorem 1.3, Corollary 4.5, the four refutations in `FinalControls` and all dependencies. The export by lean4export 3.1.0 was 662,478,108 bytes (SHA-256 `48f36195c25fef3406802c4ab73bf77f7f067c4ce3cc2654c80451de2a5d2f5b`).

The con-leche checker bundled with Lean 4.37.0-rc2 accepted 67,738 proof declarations in verified mode and matched all four targets in 46.13 seconds. The target environment contained the two independent stability statements and the two probability statements, with the necessary definitions and no project proofs. In trusted mode the checker rejected the control after 42.69 seconds at `NoiseChallenge.verifiedNearOne`. The control changed 2/π to 3/π in both stability targets.

In an earlier comparison, compiling all target definitions together made Lean reuse a generated helper from `NoiseChallenge.comparison` in the definition of `Halfspace.Ex`. Con-leche refused the `flip_near_one` target because the helper name differed. Compiling the definitions in separate modules made the exports of `threshold` and `changeProbability` and their dependencies byte-identical to those of the proof. The proof export was unchanged.

The [paper](LICENSE-PAPER.txt) is licensed under CC BY 4.0 and the [Lean development](lean/LICENSE) under the MIT License.
