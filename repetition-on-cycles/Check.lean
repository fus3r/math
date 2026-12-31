import Positioning

/-!
The two conjectures of Davies, Hatzel and Yepremyan, stated with Lean and
Mathlib definitions only. Both are strengthened: the independence number is
less than `η` times the number of vertices, for any given `η > 0`. Each proof
applies a theorem of the project directly. The axiom lists printed at the end
should contain only `propext`, `Classical.choice` and `Quot.sound`.
-/

open scoped Classical

/-- Conjecture 2 of Davies, Hatzel and Yepremyan, arXiv:2608.06254: for all
positive integers `m` and `k` there is a finite `m`-minimal Cayley graph with
chromatic number at least `k`. A relation is a list of generators and inverses
with product one. It is minimal if no proper contiguous sublist of length at
least two has product one, and proper unless it is a step followed by its
inverse. In every proper minimal relation each generator occurs not at all or
more than `m` times, counting both orientations. Here `S` also omits the
identity, generates the group and is minimal under inclusion. -/
example (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Set G),
      1 ∉ S ∧ Subgroup.closure S = ⊤ ∧ (∀ T : Set G, T ⊂ S → Subgroup.closure T ≠ ⊤) ∧
      (SimpleGraph.mulCayley S).Connected ∧
      (k : ℕ∞) ≤ (SimpleGraph.mulCayley S).chromaticNumber ∧
      ((SimpleGraph.mulCayley S).indepNum : ℝ) < η * Fintype.card G ∧
      ∀ w : List G, (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) → w.prod = 1 →
        (∀ x : G, w ≠ [x, x⁻¹]) →
        (∀ v : List G, v <:+: w → 2 ≤ v.length → v.length < w.length → v.prod ≠ 1) →
        ∀ g ∈ S, let n := w.countP (fun x => decide (x = g ∨ x = g⁻¹))
                 n = 0 ∨ m < n :=
  DHYReview.conjecture2 m k hm hk η hη

/-- Conjecture 10 of Davies, Hatzel and Yepremyan, arXiv:2410.05199: for all
positive integers `m` and `k` there is a finite graph with chromatic number at
least `k` and a proper edge-coloring in which each color used on a cycle is
used more than `m` times on that cycle. Cycles are Mathlib's `Walk.IsCycle`,
and the colors are counted on the list of edges of the cycle. -/
example (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (I : Type) (_ : Fintype I)
      (_ : DecidableEq I) (D : SimpleGraph V) (C : D.EdgeLabeling I),
      (k : ℕ∞) ≤ D.chromaticNumber ∧ (D.indepNum : ℝ) < η * Fintype.card V ∧
      (∀ (x y z : V) (h : D.Adj x y) (h' : D.Adj x z), y ≠ z →
        C.get x y h ≠ C.get x z h') ∧
      ∀ (x : V) (w : D.Walk x x), w.IsCycle → ∀ i : I,
        let n := (w.edges.pmap (fun e h => C ⟨e,h⟩) (fun _ h => w.edges_subset_edgeSet h)).count i
        ¬ (1 ≤ n ∧ n ≤ m) :=
  DHYReview.conjecture10 m k hm hk η hη

#check @Multiplicity.DHY.both
#print MultiplicityAudit.CayleyGoal
#print MultiplicityAudit.ProperGoal
#check @Multiplicity.DHY.paper_labels
#print MultiplicityAudit.AlphabetCut.OnPaperLabels
#check @MultiplicityAudit.AlphabetCut.packed_minimal
#check @Multiplicity.Transfer.comparison
#print MultiplicityAudit.AlphabetCut.UniformKept
#print MultiplicityAudit.AllBlocks.EveryBlock
#check @Multiplicity.Weighted.comparison
#check @Multiplicity.Adjacency.original
#check @MultiplicityAudit.Paper.simultaneous
#print MultiplicityAudit.Paper.AfterDeletion

#print axioms DHYReview.conjecture2
#print axioms DHYReview.conjecture10
#print axioms Multiplicity.DHY.both
#print axioms Multiplicity.DHY.paper_labels
#print axioms MultiplicityAudit.AlphabetCut.packed_minimal
#print axioms Multiplicity.Transfer.comparison
#print axioms Multiplicity.Weighted.comparison
#print axioms Multiplicity.Adjacency.original
#print axioms MultiplicityAudit.Paper.simultaneous
