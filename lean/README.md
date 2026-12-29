# The outer normalization and the descent in Section 18

The correction distinguishes orders 10, 12 and 14. At order 12 the old
test grows like a negative constant times the inverse square of the path
parameter. The corrected test has a finite limit. The files below give a
filter formulation and a calculation along the path in the [correction](../correction.pdf).
The [main text](../paper.pdf) supplies the analytic estimates.

## Scope of the Lean proofs

- [OuterWeights](OuterWeights.lean) defines comparability to a power of
  a positive radius tending to zero. The normalized weight vanishes at
  every lower degree and diverges at every higher one. Uniqueness uses
  a nontrivial filter. The simple-root weight is the pure power of order
  10. For a positive double root the angular factor is bounded from both
  sides when the angular variable is comparable to one and the cutoff is
  bounded and nonnegative. With η comparable to r³, the weights r⁶η²
  and r⁸η² have orders 12 and 14. The old quartic quotient diverges in
  absolute value if the amplitude has a lower bound of order 9. An upper
  bound of order 11 gives a bounded quotient.
- [ConcretePath](ConcretePath.lean) takes the scalar expressions obtained
  on w = z = 0, v = x³, h = x⁷, x positive and tending to zero. It constructs
  r = x(1 + x²)^(1/12), proves the radius identity, checks the sign
  condition for every fixed threshold and proves that the sixth power
  of the angular cutoff parameter tends to zero. With the cutoff one
  and Θ = B r², where B = φ(0) > 0, the signed quotient for A₁₀,
  multiplied by x², tends to −B³. The quotient itself tends to minus
  infinity. For A₁₂ the unscaled limit is −B⁴. These claims concern
  the explicit path, with Θ and the cutoff already specialized.
- [Descent](Descent.lean) assumes a vanishing initial energy and one
  inequality 0 ≤ Eⱼ ≤ Cⱼ Eⱼ₊₁ + eⱼ with a vanishing error for each
  degree down to 7. It derives convergence of every intermediate energy,
  including the additional steps in the negative cases. For each missing
  inequality a counterexample to this abstract inference is one below
  and through the missing index and zero above it.

The files leave the derivation of the angular hypotheses, the localized
commutator and moment bounds, cutoff smoothness and the measure argument
to the paper. The counterexample to a broken chain is an abstract energy
sequence. It makes no assertion about the existence of a differential
operator realizing that sequence. The embedding theorem and the
classification of metric jets lie outside this formalization.

## Lean 4.37.1

3 source files compiled with 0 warnings. The [record](verification-4.37.1.json) gives the source hashes, build order, warning counts and dependency revisions. The [toolchain](lean-toolchain) and [Lake configuration](lakefile.toml) fix Lean and [mathlib](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf).

All 31 axiom sets agree with the Lean 4.19.0 record.

The direct build used the default warning policy. The logs were checked separately for warnings. The earlier scripts and verification records refer to Lean 4.19.0. The current run used direct compilation and separate axiom checks.

From this directory, with Elan, Git and Python 3.11 or later installed, run

```sh
lake update
lake exe cache get
python verify-4.37.1.py
```

The [rebuild script](verify-4.37.1.py) checks the pinned revisions and source hashes, compiles the files in a fresh directory and compares the axiom reports by name. Use `python verify-4.37.1.py --inputs-only` for a source and configuration check without compilation. For the original commands and evidence, check out the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/4327db9ddc41cdd5b4f2ec42e14c25de732d1647).

Astra, an AI assistant from OpenAI, wrote these
files and ran the checks for version 3.1.
