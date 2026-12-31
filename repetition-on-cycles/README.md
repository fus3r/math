# Repetition on cycles of Cayley graphs

This directory contains the Lean formalization of the results of the paper
for its first construction, whose generators are not involutions. It proves
both conjectures of Davies, Hatzel and Yepremyan in a stronger form, with
independence ratio below any given $\eta>0$. The construction with
involutions in Section 11, Theorem 13 and Corollaries 14 and 15 are not
formalized.

## Reproducing the proof

Start in the directory containing this file and `lean-toolchain`.
Use [elan](https://lean-lang.org/install/) with `lake` on the path.
The first run may download the toolchain, Mathlib and its cache.
The Lean toolchain and the Mathlib revision are pinned in the project.

```sh
lake exe cache get
lake build Positioning
lake env lean Check.lean
lake env leanchecker --fresh Positioning
```

[Check.lean](Check.lean) states both conjectures using only Lean and Mathlib
definitions. Their proofs apply `DHYReview.conjecture2` and
`DHYReview.conjecture10` directly. The file also prints the statements of
the main declarations and nine axiom lists. Each list should contain only
`propext`, `Classical.choice` and `Quot.sound`. A successful kernel replay
with `leanchecker` can finish without printing anything.

The last command replays in the Lean kernel every declaration in the
environment of the root module `Positioning`, including the imported parts of
Lean and Mathlib. Without `--fresh`, `leanchecker M` replays the declarations
of every module whose name starts with `M`, all at once, so give it single
modules such as `lake env leanchecker Positioning.DHY`. In particular,
`lake env leanchecker Positioning` without `--fresh` would load every module
of the project in parallel and needs much more memory.

To check the ancillary files against the included manifest, use
`shasum -a 256 -c SHA256SUMS` in this directory.

## The statements

**Conjecture 2** of Davies, Hatzel and Yepremyan (arXiv:2608.06254) asks, for
all positive integers $m$ and $k$, for a finite Cayley graph with chromatic
number at least $k$ whose generating set is $m$-minimal. In
[Check.lean](Check.lean) the generating set $S$ of a finite group omits the
identity, generates the group and is minimal under inclusion, and the graph
`SimpleGraph.mulCayley S` is connected. A relation is a list of elements of
$S\cup S^{-1}$ with product one. Every relation other than a step followed by
its inverse, in which no proper contiguous sublist of length at least two has
product one, uses each generator not at all or more than $m$ times, counting
both orientations.

**Conjecture 10** of Davies, Hatzel and Yepremyan (arXiv:2410.05199) asks for
a finite graph with chromatic number at least $k$ and a proper edge-coloring
in which every color used on a cycle is used more than $m$ times on that
cycle. Cycles are Mathlib's `SimpleGraph.Walk.IsCycle`, and the colors are
counted on the list of edges of the cycle.

In both statements the independence number is also less than $\eta$ times
the number of vertices, for any given $\eta>0$.

| Declaration | Content |
| --- | --- |
| `DHYReview.conjecture2`, `DHYReview.conjecture10` | The two conjectures in Mathlib vocabulary ([DHYReview.lean](Positioning/DHYReview.lean)) |
| `Multiplicity.DHY.both` | Theorem 1 and Corollary 2: `CayleyGoal M k η ∧ ProperGoal M k η` ([DHY.lean](Positioning/DHY.lean)) |
| `Multiplicity.DHY.paper_labels` | Both graphs on one group, with the labels of Section 2 |
| `MultiplicityAudit.AlphabetCut.packed_minimal` | Lemma 3 for the labels of Section 2 ([AlphabetGraph.lean](Positioning/Alphabet/AlphabetGraph.lean)) |
| `Multiplicity.Transfer.comparison` | Theorem 4, for all large multiples of six and then all large primes ([Uniform.lean](Positioning/Transfer/Uniform.lean)) |
| `Multiplicity.Weighted.comparison` | The weighted comparison (16) for the first construction ([Uniform.lean](Positioning/Weighted/Uniform.lean)) |
| `Multiplicity.Adjacency.original` | The least-eigenvalue and independence bounds of Section 12 after deleting generators, for the first construction ([Original.lean](Positioning/Adjacency/Original.lean)) |
| `MultiplicityAudit.Paper.simultaneous` | The graph statements and the deletion bounds together, for all large multiples of six and then all large primes ([PaperMultiplicity.lean](Positioning/PaperMultiplicity.lean)) |

All of these theorems are unconditional. The goals `CayleyGoal` and
`ProperGoal` are defined in [Conjectures.lean](Positioning/Words/Conjectures.lean).
Cycles and the repetition condition are defined in
[Cycles.lean](Positioning/Cayley/Cycles.lean), and
[SimpleGraph.lean](Positioning/Cayley/SimpleGraph.lean) identifies them with
cycles of Mathlib's Cayley graph.

## Reading the proof

**The group.** [Language.lean](Positioning/Words/Language.lean) defines the
allowed label strings. An element of the private group is recorded by its
tensor coordinates evaluated on tuples of dual vectors
([Record.lean](Positioning/Words/Record.lean), [Linear.lean](Positioning/Words/Linear.lean)).
[Construction.lean](Positioning/Words/Construction.lean) defines the labels
and generators, and [AlphabetGraph.lean](Positioning/Alphabet/AlphabetGraph.lean)
restricts them to the labels of Section 2, with distinct eigenvalues of
$RQ^{-1}$ expressed by separability of its characteristic polynomial. The
comparison only involves the subgroup generated by the core shifts and the
private subgroups of the labels. The identification of this subgroup with
the corresponding subgroup of the tensor construction in the paper is not
formalized. The existence statements do not depend on it.

**The cycle lemma.** [Minimal.lean](Positioning/Words/Minimal.lean) proves
Lemma 3, using [Trail.lean](Positioning/Words/Trail.lean),
[Wedge.lean](Positioning/Words/Wedge.lean), [Block.lean](Positioning/Words/Block.lean)
and [Segment.lean](Positioning/Words/Segment.lean).

**From the comparison to the graphs.** [Comparison.lean](Positioning/Cayley/Comparison.lean)
gives the indicator argument of Section 2 and [Graph.lean](Positioning/Words/Graph.lean)
the two graph conclusions. [Thinning.lean](Positioning/Cayley/Thinning.lean)
proves Corollary 2 by a different random thinning from Section 10, with one
bit for each pair of a vertex and a generator.

**Representations.** [AllBlocks.lean](Positioning/Alphabet/AllBlocks.lean)
shows that the comparison for all finite-dimensional unitary representations
is equivalent to a bound for real functions on the group.
[AlphabetTargets.lean](Positioning/Alphabet/AlphabetTargets.lean) and
[Restricted.lean](Positioning/Alphabet/Restricted.lean) reduce it to the
subgroup generated by the core shifts and the private subgroups of the labels.

**The comparison theorem.** The local estimates of Section 3 are in
[LocalMix](Positioning/LocalMix), [Differences](Positioning/Differences) and
[Mixing.lean](Positioning/Words/Mixing.lean). The expansion of the core is
proved in [Expansion](Positioning/Expansion), [Blocks](Positioning/Blocks) and
[Elimination](Positioning/Elimination), and the sample of Section 4 is in
[Selection](Positioning/Selection) and [Draw](Positioning/Draw). The limit
over primes and the separation of invariant subgroups in Section 5 use
[Ultra](Positioning/Ultra), [Models](Positioning/Models),
[Residue](Positioning/Residue), [Script](Positioning/Script) and
[Cutoff](Positioning/Cutoff). The bad types of Section 5 are handled by a
finite estimate along a central series in [Layers](Positioning/Layers),
instead of the loop argument of Lemma 6. [Frames](Positioning/Frames)
contains the compression and frame arguments of Section 7.
[Multiplicity](Positioning/Multiplicity) contains the estimate for commuting
letters of Section 6, the single-occurrence lemma of Section 7, and the path
counts and the induction of Sections 8 and 9. [Transfer](Positioning/Transfer)
assembles the comparison theorem.

**Deletion.** [Weighted](Positioning/Weighted), [Deletion](Positioning/Deletion)
and [Adjacency](Positioning/Adjacency) prove the weighted comparison and the
least-eigenvalue bound of Section 12 for the first construction.
[Quasirandom](Positioning/Quasirandom) gives the dimension bound for
representations of the core and the masked expansion estimate.
