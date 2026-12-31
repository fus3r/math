import Positioning.Selection.Rich

/-! Compactness at each fixed block dimension gives a prime cutoff
above which no successful sample exists. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A B M J L N T E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]
    {ε δ t : ℝ} {D : Directions A B M} {S : Finset (Op A B)}

variable [Nonempty A] [Nonempty M] [Nonempty J] {q : ℕ}

theorem cutoff (N : Type) [Fintype N] [DecidableEq N] (hd : 0 < δ) (ht : 0 < t)
    (ht' : admissible δ ((δ/2)*(δ^2/64)) t) (he : error J ε ≤ t)
    (hq : IsEmpty (Violation D J (depth m (Near A M J)+1) δ ε q)) :
    ∃ n, ∀ p ≥ n, ∀ [Fact p.Prime],
      IsEmpty (Witness N D J (Fin (q+1)) m p (D.vocab q) ε δ t) := by
  by_contra! h
  choose pr hp hi hv using h
  let _ : ∀ i, Fact (pr i).Prime := hi
  let V (i : ℕ) := Classical.choice (hv i)
  have hg : Tendsto pr along atTop := by
    refine tendsto_atTop.2 fun a => Ultra.late ?_
    filter_upwards [eventually_ge_atTop a] with i h
    exact h.trans (hp i)
  obtain ⟨R,hR⟩ := Limit.large (Sequence.sample V hg) hd ht ht' he
    (fun i => (V i).a) (fun i => (V i).x) (fun i => (V i).success)
  exact hq.false ⟨Sequence.tower V hg,Sequence.sample V hg,Sequence.rich V hg,
    Sequence.series V hg,R,hR⟩

end
end Multiplicity.Selection

