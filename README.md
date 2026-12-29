# Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds

Zirun Nie · Qiuzhen College, Tsinghua University · 16 December 2026 · Version 3.1

[Paper (PDF, 229 pages)](paper.pdf) · [Correction to §18 (PDF, 2 pages)](correction.pdf) · [Paper source](paper.tex) · [Correction source](correction.tex) · [Paper page](https://ghoulrabbit.github.io/curvature-zero-embedding/)

Can a smooth three-dimensional metric be locally isometrically embedded in Euclidean six-space at a point where curvature and its first covariant derivative both vanish? This preprint gives sufficient conditions for the smooth Schläfli problem in dimension three. The general case remains open.

**Lean 4.37.1.** [`lean-v4.37.1`](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/lean-v4.37.1) fixes the proof files and toolchain for this check. See [build instructions](lean/README.md) and the [Lean 4.19.0 snapshot](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/4327db9ddc41cdd5b4f2ec42e14c25de732d1647). The manuscript remains at version 3.1. Its statements and the scope of the formalization are unchanged.

## Correction to §18 of versions 1.0 and 2.0

At a double root with negative quartic coefficient (g < 0), the outer weight W<sub>b</sub> = r⁶η² has order twelve. The quotient W<sub>b</sub>/r¹⁰ tends to zero, so the earlier argument after (121) used an inadmissible initial test. The corrected proof starts with A₁₂ and descends through degrees 11, 10, 9, 8 and 7. Simple roots and the positive quartic case still start at degree ten.

This repairs the proof of the −11/12 estimate in Proposition 16.1, used in §19 and in the mixed estimate of Proposition 25.1. The statements of the earlier theorems are unchanged. The [correction](correction.pdf) gives a family exposing the failure and the full descent. See also [§18.6](paper.pdf#page=82) and [§19](paper.pdf#page=85) in version 3.1.

## A test for arbitrarily high finite contact

Write R<sub>j</sub> for the degree-j part of curvature in normal coordinates at the point o, where R(o) = ∇R(o) = 0. A mixed component of R₂ of rank at least two already suffices. Otherwise a nonzero R₂ has the form Aℓ². Put W = ker ℓ and let C be the restriction of R₃ to W.

**When C ≠ 0**, [Theorem 41.1](paper.pdf#page=192) gives a smooth local embedding if there is no smooth regular arc through o along which both R and ∇R vanish to infinite order at o. A square can persist through many successive curvature terms. Following its center and solving a transport equation on a returning separatrix lets the argument continue to arbitrary finite order.

**When C = 0**, [Theorem 44.1](paper.pdf#page=208) requires the same absence of a flat critical arc, a nonvanishing condition on H(ℓ, ·) for H = R₄ restricted to W, and a covector pair whose nonzero binary quartic has only simple complex projective roots apart from at most one ordinary double root. [Theorem 45.1](paper.pdf#page=211) treats certain cases with two tangent axes under separate sign conditions.

The earlier tests for signed profiles, curves of infinite-order curvature zeros and intersecting sheets of flat points remain in [§§28–32](paper.pdf#page=119).

## Undetermined metric coefficients

How many metric coefficients remain undecided?

Fix the lower metric coefficients, with R₂ ≠ 0. The last two columns bound the dimension of a closed semialgebraic set containing the jets left open by the respective tests. Outside the indicated set every smooth completion admits a local embedding. The [summary table](paper.pdf#page=4) gives the hypotheses for higher orders.

| Varying orders | Dimension | v2 bound | v3 bound |
| --- | ---: | ---: | ---: |
| 5 | 126 | 115 | 113 |
| 5 and 6 | 294 | 275 | 268 |
| 5 through 7 | 510 | 480 | 471 |
| 6 alone | 168 | 162 | 155 |

In the common-square case with C ≠ 0, at fixed lower orders the bounds are 203 of 216 for order seven and 257 of 270 for order eight. The bounds describe the reach of sufficient tests. Some jets left open have explicit embeddable representatives.

## The size of the arc condition and its sharp exponents

Fix the metric through order four with R₂ = Aℓ² ≠ 0. For N ≥ 3 consider the jets through order N + 2 admitting a regular arc c through o with R(c(s)) = O(s<sup>N+1</sup>) and ∇R(c(s)) = O(s<sup>N</sup>). [Theorem 46.1](paper.pdf#page=217) gives this set exact codimension 13(N − 2). Every such jet has an analytic representative with an analytic arc along which both tensors vanish identically. For N ≥ 4 each nonempty fiber over the previous order has codimension 13 or 14, and both occur.

Outside that set, [Theorem 47.1](paper.pdf#page=223) gives sharp lower bounds |R| + r|∇R| ≥ c r<sup>M</sup> for distance r to o. For C ≠ 0 the exponent is N if there is no common triple root, and max{N, 3k/2} at a common triple root, with k the largest odd integer below N. For C = 0 the theorem allows a scalar measurement with nonzero quadratic coefficient and nonzero quartic having real projective roots of multiplicity at most two. Then M = N except at N = 4, where M = 9/2. This last measurement condition applies to the lower bound alone. The embedding tests keep their separate hypotheses.

## 曲率及其一阶导数消失处的三维局部等距嵌入

曲率和一阶导数同时为零时，三维光滑黎曼度量能否局部等距嵌入六维欧氏空间？

第三版给出新的充分条件。若曲率二次项为非零的 Aℓ²，三次项在平面 ker ℓ 上的限制至少有一个分量非零，只要不存在一条经过基点的光滑正则弧，使曲率及其协变导数沿弧在基点同时消失到无穷阶，就能局部光滑等距嵌入。三次限制全为零时，第 44、45 节另有条件。一般情形仍然开放。

固定至四阶且曲率二次项非零，五至七阶度量系数共 510 维，判据留下的范围至多 471 维。临界弧条件的精确余维与最优幂次见第 46、47 节。落在判据所留范围内的度量仍有可嵌入的例子。

**第 18 节勘误**　前两版在二重根的负四次项分支用了十阶起始测试。该处权重为十二阶，第三版已改从十二阶逐级降到七阶，补齐了命题 16.1 中 −11/12 估计的证明。各定理原陈述保留。

## Earlier work

The reduced characteristic geometry goes back to [Bryant, Griffiths and Yang](https://publications.ias.edu/sites/default/files/characteristics.pdf). [Nakamura and Maeda](https://doi.org/10.3792/pjaa.62.257) treated nonzero curvature in dimension three. [Poole](https://doi.org/10.1080/03605302.2010.506940) treated cleanly vanishing curvature. This paper starts where R and ∇R vanish together.

## Verification and scope

Version 3.1 adds [31 Lean theorems](lean/README.md) on the outer weight orders, the divergent old test, its finite replacement along the correction path and the descent to order seven. The localized inequalities used in the descent are analytic inputs. [Verification record](lean/verification-4.37.1.json).

Run `python -I verify.py` with Python 3.10 or newer. The [stand-alone program](verify.py) uses the standard library with assertions enabled. Its [recorded output](verification.txt) includes the earlier polynomial, frame, moment and iteration checks, 11,304 and 1,176 endpoint comparisons for the two later scalings, 159,598 comparisons for the power bounds, 78 explicit metrics and 112 fiber examples.

For the correction, the program evaluates the counterexample family at 80 rational inputs, checks 110 moment orders and makes 264 Taylor remainder comparisons. Separate Codex reviews checked the change of initial weight, the nested cutoffs, the two added degrees and selected later estimates. These are finite tests and local proof reviews. The analytic estimates and nonlinear iteration have no complete independent verification or Lean formalization.

I proposed the problem as a research goal. Astra, an AI assistant from OpenAI, developed the arguments, searched the literature, drafted the manuscript and ran the finite tests. Other Codex sessions contributed to the matrix criterion, the fiber counts and the correction. The Acknowledgment records the scope of these contributions.

## Earlier versions

[Version 3.0](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/2e87f36cc0c6c65708532bafc521db25bece168e) contains the corrected argument and the finite checks.

[First version (1.0)](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/db8e70601926418b9f39364d3a2201b3e802ca41) · [PDF 1.0](https://github.com/GhoulRabbit/curvature-zero-embedding/blob/db8e70601926418b9f39364d3a2201b3e802ca41/paper.pdf) · [§18, line 2188](https://github.com/GhoulRabbit/curvature-zero-embedding/blob/db8e70601926418b9f39364d3a2201b3e802ca41/paper.tex#L2188) · `db8e70601926418b9f39364d3a2201b3e802ca41`

[Previous version (2.0)](https://github.com/GhoulRabbit/curvature-zero-embedding/tree/4a0294799558e21880911a3f3f9d056e77e8f2f3) · [PDF 2.0](https://github.com/GhoulRabbit/curvature-zero-embedding/blob/4a0294799558e21880911a3f3f9d056e77e8f2f3/paper.pdf) · [§18, line 2238](https://github.com/GhoulRabbit/curvature-zero-embedding/blob/4a0294799558e21880911a3f3f9d056e77e8f2f3/paper.tex#L2238) · `4a0294799558e21880911a3f3f9d056e77e8f2f3`

## Citation

Zirun Nie. Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds. Preprint, version 3.1, 16 December 2026. https://ghoulrabbit.github.io/curvature-zero-embedding/

[Citation file](CITATION.cff) · [GitHub repository](https://github.com/GhoulRabbit/curvature-zero-embedding)

Paper SHA-256 `54b4ab7ae1a6b89501e0547e86cfb6d1235a12eade1c2bc88d9fd54a716ec792`

Correction SHA-256 `4997eab7d1d729646860367b1e2b089943492ee6a49b05a2ecee7367000d606f`
