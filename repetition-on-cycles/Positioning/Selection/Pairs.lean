import Positioning.Selection.Assignment

/-! The two core factors at a slot cancel, leaving exactly the
old-input test used in the limiting model. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {G E : Type} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem center_symm (π : Rep G E) (D : Subgroup G) (x y : E) :
    ⟪center π D x,y⟫ = ⟪x,center π D y⟫ := by
  rw [center,center,inner_sub_left,inner_sub_right,proj_symm]

theorem common (π : Rep G E) (g a b : G) (D H : Subgroup G) (x : E) :
    ⟪center π D (π (a⁻¹*b) (center π H x)),x⟫ =
      ⟪π (g*a) (center π D x),π (g*b) (center π H x)⟫ := by
  rw [center_symm,real_inner_comm,Multiplicity.shift,← Multiplicity.action,mul_inv_rev,
    mul_assoc,inv_mul_cancel_left]

open Words
variable {N : Type} [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]

namespace Population
variable (U : Population N m p)

variable {A M J L Z : Type} (h : Z → M → K N p)
    (b : K N p) (P : Draw.Ω A M J L (K N p) (V N p) Z)

theorem test_eq [Fintype L] (x : U.E) (hv : Draw.admissible U.valid (turn b) P) :
    ⟪test (U.atom h b P) (U.localAt h b P) U.π x,x⟫ =
      Draw.score (U.F x) b (turn b) P := by
  rw [test,avg_inner,Draw.score]
  refine expect_congr rfl fun l _ => ?_
  rw [U.pair_input h b P x hv,U.pair_input h b P x hv]
  exact common _ _ _ _ _ _ _

end Population

end
end Multiplicity.Selection

