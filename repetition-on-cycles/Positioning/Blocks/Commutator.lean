import Positioning.Blocks.Swap

/-! Eighteen shears implement a commutator on a single block. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

theorem comm_eq (h : i ≠ j) (a b : UnitMat N F) :
    (pair h a * pair h b * pair h (b*a)⁻¹).val = corner i (⁅a,b⁆).val := by
  apply col_ext
  intro k
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,Matrix.mul_assoc]
  by_cases hi : i = k
  · subst k
    rw [pair_left,← Matrix.mul_assoc,Matrix.mul_assoc (pair h a).val,pair_left,
      ← Matrix.mul_assoc,pair_left,corner_same,commutatorElement_def,_root_.mul_inv_rev]
    simp only [Units.val_mul,Matrix.mul_assoc]
  by_cases hj : j = k
  · subst k
    rw [pair_right,← Matrix.mul_assoc,Matrix.mul_assoc (pair h a).val,pair_right,
      ← Matrix.mul_assoc,pair_right,corner_other hi,inv_inv,Units.val_mul,
      Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (b⁻¹).val,
      Units.inv_mul,Matrix.one_mul,Units.inv_mul,Matrix.mul_one]
  rw [pair_else _ _ hi hj,Matrix.mul_assoc,pair_else _ _ hi hj,pair_else _ _ hi hj,corner_other hi]

theorem Cheap.commutator (hc : Cheap f d) (h : i ≠ j) (a b : UnitMat N F) :
    Price f i (⁅a,b⁆).val (18*d) := by
  refine ⟨_,comm_eq h a b,(map_mul_le_add f _ _).trans ?_⟩
  have he := (map_mul_le_add f _ _).trans (add_le_add (pair_cost hc h a) (pair_cost hc h b))
  linarith [pair_cost hc h (b*a)⁻¹]

end
end Multiplicity.Blocks

