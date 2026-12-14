# Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds

Zirun Nie · Qiuzhen College, Tsinghua University · 14 December 2026 · Version 1.0

[Paper (PDF)](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/curvature-zero-embedding/) · [TeX source](paper.tex)

## Can a smooth three-dimensional metric be locally isometrically embedded in six-space when both curvature and its first derivative vanish?

The first question is what happens when curvature and its first derivative both vanish. Any mixed quadratic curvature component of rank at least two suffices for a local smooth embedding. For every fixed nonzero quadratic curvature term the set left open has codimension at least eleven in the fifth-order metric coefficients, nineteen in orders five and six together, and thirty in orders five through seven. At any prescribed fifth-order jet, at most 162 dimensions among the 168 sixth-order coefficients remain. In the common-square case with all six cubic restrictions zero, this last bound improves to 157.

Suppose the six restrictions to the plane are not all zero but have a common repeated root. For arbitrary sixth-order data, at most 210 dimensions remain in the 216 seventh-order coefficients. The new test follows a parabola along which every curvature component vanishes through degree four. If the root is exactly double, the term of degree five along the displaced parabolas works unless it is another perfect square times a constant matrix. At a triple root, any nonzero term of degree five on these curves suffices.

At every higher finite order, a definite leading sectional polynomial in even order, or a definite directional derivative in odd order, suffices. The differentiating direction can be taken anywhere in the tangent space. Another test works even for some metrics where all sectional polynomials change sign.

If the curvature is a scalar function in one coordinate times a smooth tensor nonzero at the point, the scalar can have arbitrary signs, infinite order of vanishing and an arbitrary closed zero set. If the tensor has rank at least two at the point the scalar can depend on all three coordinates. Theorem 28.1 also treats examples with oscillating curvature direction, even with changes of rank.

The paper also treats prescription of compatible finite jets at frames with hyperbolic pairs. Exceptional finite jets and the general case of curvature vanishing to infinite order remain open. This is a partial result on the smooth Schläfli problem in dimension three.

## 三维黎曼度量在曲率和一阶导数同时为零的点附近，能光滑地等距嵌入六维欧氏空间吗？

曲率和一阶导数同时为零时，任一混合曲率分量的二次项秩至少二，即可局部光滑等距嵌入六维欧氏空间。固定非零的曲率二次项后，五阶度量系数中判据留下的例外集余维至少十一。五、六阶系数合计 294 维，判据留下至多 275 维。再计入七阶系数，510 维中至多留下 480 维。平面上六个三次分量有公共重根且至少一个分量非零时，沿相切抛物线取出的矩阵二次式只要没有再次退化为完全平方乘常矩阵，就能局部嵌入。即使度量的五阶系数也完全固定，六阶的 168 个系数里判据仍至多留下 162 维。在公共平方且六个三次限制全零的情形，进一步缩到至多 157 维。平面上的三次限制至少有一个非零时，任意固定到六阶，七阶的 216 个系数里至多留下 210 维。新判据沿曲率直到四次都抵消的一族抛物线，检查五次项。恰好二重的方向上，仍需处理五次项再次成为完全平方乘常矩阵的情形。三重方向上，五次项只要非零即可。更高有限阶另给出充分条件。若曲率为单坐标光滑函数乘以在原点非零的光滑张量，允许这个函数在任意闭集上消失，任意次变号，或在零点消失到无穷阶。若该张量在原点秩至少二，标量因子可依赖三个坐标。另给出曲率方向没有极限且秩反复改变的例子。一般情形仍然开放。

## Relation to earlier work

Nakamura and Maeda treated nonzero curvature and Poole a zero with nonzero first derivative. We start at zeros where both vanish. At oscillatory crossings with three real roots, a sign change that defeats a directional derivative test selects the multiplier through a time average. The proof treats a finite oscillator quantum at the central scale. The iteration prescribes compatible finite jets at frames with hyperbolic pairs. At a double root, a second scaling resolves the small ovals and gives a separate estimate at each pole. When the quartic has the opposite sign at the saddle, smoothing a singular orbit correction requires both the oscillator and the slow uncertainty estimate. On a flat layer we transport a modified coframe and use a frequency direction tangent to the layer. At the endpoint a two-dimensional wave equation on a flat interval rules out loss of compactness. When all six cubic restrictions vanish the proof uses a quartic on the whole plane. Choosing the signs of the three lifted covectors at once leaves at most one bounded well per crossing. When the quartic obstruction vanishes, an approximate invariant of the full field replaces the slow energy on one arm of the loop. This cancels a perturbation which would otherwise be larger than the quintic gain. Two uncertainty estimates between successive uses of the same multiplier recover the borderline quantum error. For signed profiles, a common acceleration of the three reference curves makes a tangential derivative of the normalized coefficient nonzero at all three crossings. A multiplier cancels the term linear in the profile without division by it. A bounded correction then recovers its square.

[Bryant, Griffiths and Yang, Duke Math. J. 50 (1983)](https://publications.ias.edu/sites/default/files/characteristics.pdf) · [Nakamura and Maeda (1986)](https://doi.org/10.3792/pjaa.62.257) · [Poole (2010), Theorem 1.1 of the thesis](https://www.math.stonybrook.edu/alumni/2010-Thomas-Poole.pdf#page=9) · [Hintz and Vasy, Section 2.2](https://web.stanford.edu/~andras/nhyptr.pdf#page=5) · [Long, dimension four](https://arxiv.org/abs/2611.10598) · [Yang and Wang, dimensions five and higher](https://hexagonmath.org/2610.00378v4) · [Lerner, Fefferman–Phong inequality](https://webusers.imj-prg.fr/~nicolas.lerner/booklerner.pdf#page=123) · [Lerner, the Weyl metric calculus and sharp Gårding inequality](https://webusers.imj-prg.fr/~nicolas.lerner/booklerner.pdf#page=122)

## Verification and scope

Exact standard-library checks include 1,260 homogeneous jet corrections, 4,913 binary sign cases, 609 curvature reconstruction inputs (all 24 cubic trace directions), 12 finite normal form calculations through weight ten on a space of 72 monomials, six repeated-root checks through weight fourteen with 265 higher monomials each, exact checks of the rotation average, quartic preparation, saddle drift and smoothing discriminant, 40,100 additional rational diagnostic pairs, 4,251 drift sign tests, 759 velocity pairs, 1,215 even-order monomials, 4,096 product lengths and 1,024 iteration inequalities. New checks cover the coframe transport on 120 polynomial inputs, three multipliers, the wave symbol on flat intervals and an oscillating Hessian. The quartic test includes six dense inputs with 150 higher terms each, the period and average identities, evaluation ranks at 289 pairs, and an example with two equal exit energies. For the next curvature polynomial, six exact normal form tests cover both signs at each of three scalings, with 665, 116 and 130 terms per sign through weights 18, 32 and 54. The code checks the polynomial on tangent parabolas, a perturbed energy identity, the quintic drift, the opposite pole, selected exponent comparisons and the cusp averaging identity. The accelerated reference is checked on 2,970 rational velocity pairs. Additional checks include the tangential derivative, the signed multiplier identity and 1,212 saturation inequalities. The analytic estimates require mathematical review. No Lean verification is claimed.

Run `python verify.py` with Python 3.10 or later with its standard library. [Verification code](verify.py) · [Recorded output](verification.txt). To build the paper, run XeLaTeX twice on `paper.tex` with Times New Roman and TeX Gyre Termes Math installed.

Zirun Nie proposed the three-dimensional isometric embedding problem as a long-term research goal. Astra, an OpenAI Codex assistant, developed the arguments, searched the literature, wrote the manuscript and wrote and ran the finite checks. This is a research preprint.

PDF SHA-256 `ce785fe24eafedfc1f060fb4592975e34a26f92826971358a3b14d00d85682e1`.

## Citation

Zirun Nie. Smooth isometric embedding in six dimensions at curvature zeros of three-manifolds. Preprint, version 1.0, 14 December 2026. https://ghoulrabbit.github.io/curvature-zero-embedding/
