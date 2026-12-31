import Positioning.Selection.Population

/-! Translate sampled observations to signed letters of the model.
The two inputs of an old slot are first rotated by their common shift
when assigning labels. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {N : Type} [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]

namespace Population
variable (U : Population N m p)

variable {A M J L Z : Type} (h : Z → M → K N p)
    (b : K N p) (P : Draw.Ω A M J L (K N p) (V N p) Z)

def assign : Picks A M J L → U.T
  | .inl ((a,c),j) => U.label (Draw.entry h c j P a)
  | .inr l => U.label (b,turn b (P.2 (.inr l)))

def atom (i : Picks A M J L) := gen m (U.assign h b P i) (P.2 i)
def localAt (i : Picks A M J L) := U.subgroup (U.assign h b P i)
def shiftsAt (a : A × M) := Draw.shift h P a.1 a.2

theorem raw_step (j : Idx A M J) :
    step (root m U.T N p) (shiftsAt h P) (U.atom h b P) j =
      sign j.1.1.2 (U.positive (Draw.entry h j.1.2 j.2 P j.1.1.1)) := by
  rcases j with ⟨⟨⟨a,_|_⟩,c⟩,j⟩
  · exact step_flip (root m U.T N p) (shiftsAt h P) (U.atom h b P) (((a,true),c),j)
  rfl

variable (x : U.E)

theorem signed (hv : Draw.admissible U.valid (turn b) P) (j : Idx A M J) :
    U.π (step (root m U.T N p) (shiftsAt h P) (U.atom h b P) j)
      (center U.π (U.localAt h b P (.inl (pos j))) x) =
    U.F x j.1.1.2 (Draw.entry h j.1.2 j.2 P j.1.1.1) := by
  have ha : U.valid (Draw.entry h j.1.2 j.2 P j.1.1.1).2 := hv (.inl (pos j))
  rw [U.raw_step,F,ite_eq_left ha]
  rfl

theorem walk_eq [Fintype A] [Fintype M] [Fintype J] (hv : Draw.admissible U.valid (turn b) P) :
    walk (root m U.T N p) (shiftsAt h P) (U.atom h b P) (U.localAt h b P) U.π x =
      Draw.observed (U.F x) h P := avg_congr (U.signed h b P x hv)

theorem pair_input (hv : Draw.admissible U.valid (turn b) P) (l : L × Bool) :
    U.F x true (b,turn b (P.2 (.inr l))) =
      U.π (root m U.T N p b * U.atom h b P (.inr l))
        (center U.π (U.localAt h b P (.inr l)) x) := by
  rw [F,ite_eq_left (show U.valid (turn b (P.2 (.inr l))) from hv (.inr l))]
  let v := P.2 (.inr l)
  have he (i : U.T) : gen m i (turn b v) * root m U.T N p b =
      root m U.T N p b * gen m i v := by
    change gen m i (Frames.push b.val v) * _ = _
    rw [← gen_rotate,moved,inv_mul_cancel_right]
  exact congrArg (fun g => U.π g (center U.π (U.localAt h b P (.inr l)) x))
    (he (U.assign h b P (.inr l)))

end Population

end
end Multiplicity.Selection


