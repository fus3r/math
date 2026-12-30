# Exposing a whole generator in a random Cayley graph

This directory contains the Lean formalization of Theorem 1.
The declaration `FixedCayley.fixed_two` in
[Main.lean](Positioning/FixedCayley/Main.lean) gives the displayed
constant 2. The declarations in all 132 local proof modules match
the independently checked version.

## Reproducing the proof

Start in the directory containing this file and `lean-toolchain`.
Use [elan](https://lean-lang.org/install/) with `lake` on the path.
The first run may download the toolchain, Mathlib and its cache.
The Lean toolchain and the Mathlib revision are pinned in the project.

```sh
lake exe cache get
lake build Positioning.FixedCayley.Main
lake env lean Check.lean
lake env leanchecker --fresh Positioning.FixedCayley.Main
```

[Check.lean](Check.lean) states Theorem 1 using only Lean and Mathlib
definitions. Its proof applies `FixedCayley.fixed_two` directly.
The file also prints four axiom lists. Each should contain only
`propext`, `Classical.choice` and `Quot.sound`. A successful kernel
replay with `leanchecker` can finish without printing anything.

To check the ancillary files against the included manifest, use
`shasum -a 256 -c SHA256SUMS` in this directory.

## The statement

For every sufficiently large **fixed** $k$, draw $g_1,\ldots,g_k$ independently
and uniformly in $\mathrm{SL}_2(\mathbb F_p)$. As $p$ grows through the primes,
the probability tends to one that **on this same tuple** every nontrivial
irreducible unitary representation $\pi$ satisfies

$$
\left\|\sum_{i=1}^{k}(\pi(g_i)+\pi(g_i)^*)\right\|
\le 2\sqrt{2k-1}+2k^{-1/2-1/4000}.
$$

Repeated draws and inverse terms count with multiplicity. The bound controls
both spectral edges. The threshold $k_0$ is existential.

| Theorem in `FixedCayley` | Conclusion |
| --- | --- |
| `fixed` | [`FixedAudit.Target`](Positioning/FixedCayley/Statement.lean), with absolute $C>0$ and $k_0\ge 2$ chosen before $k$ |
| `fixed_two` | The same prime limit with the explicit constant $C=2$ |
| `fixed_counting` | For each such $k$ and each $\varepsilon>0$, the fraction with an outlier of either sign is eventually below $\varepsilon$ |
| `fixed_regular` | The norm bound on the [right regular action](Positioning/FixedCayley/Regular.lean) restricted to functions of sum zero |

All four theorems are unconditional. To check the sampling and quantifiers,
read `Sample`, `fraction`, `success`, `Good` and `edge` in [Statement.lean](Positioning/FixedCayley/Statement.lean).
`sample_card` gives the denominator $|G|^k$ and `prime_filter_nonempty` rules out
a vacuous limit. `adjacency_apply` identifies the adjoint with the inverse action.
`good_iff_regular` proves the block and regular formulations equivalent for
each tuple at each nonnegative threshold.

## Reading the proof

Start at [Reduction.lean](Positioning/FixedCayley/Reduction.lean). `fixed_of_words` reduces the
spectral theorem to two group estimates. [ShortWords.lean](Positioning/FixedCayley/ShortWords.lean)
supplies `short : Short` and [Mixing.lean](Positioning/FixedCayley/Mixing.lean) supplies
`mixing : Mixing (1/16)`. The remaining argument of `fixed_of_words` is the
numerical inequality $0<1/16$. [Main.lean](Positioning/FixedCayley/Main.lean) discharges all three.

### Word estimates for SL₂ (section 2)

* [Quasirandom.lean](Positioning/FixedCayley/Quasirandom.lean) gets a dimension bound from a shear
  eigenvalue and its diagonal conjugates. [ShortTrace.lean](Positioning/FixedCayley/ShortTrace.lean)
  combines it with character orthogonality and a centralizer bound. If the
  upper right entry is nonzero, the normalized real character has absolute
  value at most $p^{-1/8}$ for sufficiently large $p$.
* In the [polynomial chart](Positioning/FixedCayley/Chart.lean), translating one parameter by $x$
  makes the leading matrix a rank-one product $(1,l)^T(r,-1)$.
  [Line.lean](Positioning/FixedCayley/Line.lean) and [Separation.lean](Positioning/FixedCayley/Separation.lean) use this
  for all reduced words up to length $(\log p)/k^3$ simultaneously.
* The conditional mixing proof uses **one ratio of two fresh evaluations**.
  Freeze the old tuple and write $f(y)$ for a word involving the fresh letter.
  Outside a set of old tuples of probability tending to zero,
  [`word_spread`](Positioning/FixedCayley/WordSpread.lean) proves, for independent uniform $y,z$,

  $$
  |S|<(D+1)^3\quad\Longrightarrow\quad
  \Pr[f(y)^{-1}f(z)\in S]\le (40|w|+16)(D+1)/p.
  $$

  [Vanishing.lean](Positioning/FixedCayley/Vanishing.lean) constructs a polynomial vanishing on
  $S$ in three matrix coordinates. Two independent directions and a common
  parameter shift give the root count in [Spread.lean](Positioning/FixedCayley/Spread.lean).
  [Peak.lean](Positioning/FixedCayley/Peak.lean) takes $D=\lfloor p^{7/8}\rfloor$ to control large
  correlations of a centered projection. [GramMixing.lean](Positioning/FixedCayley/GramMixing.lean)
  uses Cauchy–Schwarz to obtain the $p^{-1/16}$ saving for arbitrary
  indicator weights on the fresh draw.

### Rank estimates and Schur complements (sections 3–6)

[Family.lean](Positioning/FixedCayley/Family.lean) reduces each signed inequality to a finite family
of blocks whose dimensions and count are bounded by $p^4$. [Seed.lean](Positioning/FixedCayley/Seed.lean)
uses even moments to deduce `InitialEstimate 14` from `Short`.
[Gain.lean](Positioning/FixedCayley/Gain.lean) iterates a comparison of normalized spectral ranks
until their discreteness forces them to vanish. The weighted estimate in
[Conditional.lean](Positioning/FixedCayley/Conditional.lean) controls exceptional steps.

[Test.lean](Positioning/FixedCayley/Test.lean) derives that comparison from a Schur complement.
It requires a lower bound $w/2$ on the whole space. [Poisson.lean](Positioning/FixedCayley/Poisson.lean)
centers the contributions of powers of the incoming generator.
[Continuation.lean](Positioning/FixedCayley/Continuation.lean) uses a resolvent identity along a
finite mesh to retain the fresh letter in the approximation.
[Bulk.lean](Positioning/FixedCayley/Bulk.lean) then applies conditional mixing.
[RoughBound.lean](Positioning/FixedCayley/RoughBound.lean) obtains error $k^{-1+1/5000}$ after
fourteen improvements, allowing one heavier initial letter.

### Curvature and the final bound (sections 7–9)

The formalization uses the auxiliary scalar walk of Sections 7–9. Write $H$ for the prefix walk, $A=U+U^*$ for a distinguished
independent letter, $\delta=k^{-1/250}$, $t=1-\delta$, $v=\delta^{12}$.
At the shifted point $b'$ from [Green.lean](Positioning/FixedCayley/Green.lean), the free resolvent
has root mean $t$. [AuxWalk.lean](Positioning/FixedCayley/AuxWalk.lean) uses

$$
R=(b'I-H)^{-1},\qquad K=H+v(2tI-ARA).
$$

[AuxSeed.lean](Positioning/FixedCayley/AuxSeed.lean) starts the rank estimate for $K$ by polynomial
truncation. [AuxTransfer.lean](Positioning/FixedCayley/AuxTransfer.lean) uses a second-order
resolvent expansion, parity and [a trace bound](Positioning/FixedCayley/PositiveTrace.lean) to
prove the comparison for $K$. [AuxGain.lean](Positioning/FixedCayley/AuxGain.lean) gives the
curvature bound. [Sharp.lean](Positioning/FixedCayley/Sharp.lean) combines it with the heavier
letter estimate to supply the full-space positivity required by `Test`,
and hence `SharpMoves`.

[Limit.lean](Positioning/FixedCayley/Limit.lean) combines the initial estimate with these moves.
At width $k^{-1-1/3200}$ the iteration costs a factor $k^{1/16000}$,
leaving $k^{-1-1/4000}$ in the scaled walk. [Edge.lean](Positioning/FixedCayley/Edge.lean)
undoes the scale $\sqrt{2k-1}/(2k-2)$ and intersects the two signed events.
This gives the exact tree edge and the stated error with $C=2$.
