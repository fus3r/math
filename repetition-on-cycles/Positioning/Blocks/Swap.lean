import Positioning.Blocks.Corner

/-! A signed block swap uses three shears. Two swaps give the
diagonal pair of an arbitrary unit and its inverse. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

abbrev UnitMat (N F : Type) [Fintype N] [DecidableEq N] [Field F] := (Mat N F)ˣ

theorem hit (h : i ≠ j) (u : Mat N F) :
    (shear h u).val * col F N j = col F N j + col F N i * u := by
  rw [show (shear h u).val = 1 + Frames.step i j u from rfl]
  rw [Frames.step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,col_self,Matrix.mul_one]

theorem miss (h : i ≠ j) (u : Mat N F) {k : B} (hk : j ≠ k) :
    (shear h u).val * col F N k = col F N k := by
  rw [show (shear h u).val = 1 + Frames.step i j u from rfl]
  rw [Frames.step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,col_other hk,Matrix.mul_zero,add_zero]

def swap (h : i ≠ j) (a : UnitMat N F) : Big B N F :=
  shear h a.val * shear h.symm (-(a⁻¹).val) * shear h a.val

theorem swap_cost (hc : Cheap f d) (h : i ≠ j) (a : UnitMat N F) :
    f (swap h a) ≤ 3*d := by
  unfold swap
  refine (map_mul_le_add f _ _).trans ?_
  have hl := (map_mul_le_add f _ _).trans (add_le_add (hc h a.val) (hc h.symm (-(a⁻¹).val)))
  linarith [hc h a.val]

theorem swap_left (h : i ≠ j) (a : UnitMat N F) :
    (swap h a).val * col F N i = -(col F N j * (a⁻¹).val) := by
  rw [swap,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,
    miss h _ h.symm,Matrix.mul_assoc,hit,Matrix.mul_add,miss h _ h.symm,
    ← Matrix.mul_assoc,hit,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  abel

theorem swap_right (h : i ≠ j) (a : UnitMat N F) :
    (swap h a).val * col F N j = col F N i * a.val := by
  rw [swap,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,
    hit,Matrix.mul_assoc,Matrix.mul_add,miss h.symm _ h,← Matrix.mul_assoc,hit,
    Matrix.add_mul,Matrix.mul_assoc,Matrix.neg_mul,Units.inv_mul,Matrix.mul_neg,Matrix.mul_one]
  rw [add_left_comm,add_neg_cancel,add_zero,← Matrix.mul_assoc,miss h _ h.symm]

theorem swap_else (h : i ≠ j) (a : UnitMat N F) {k : B} (hi : i ≠ k) (hj : j ≠ k) :
    (swap h a).val * col F N k = col F N k := by
  rw [swap,SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,
    miss h _ hj,Matrix.mul_assoc,miss _ _ hi,miss _ _ hj]

def pair (h : i ≠ j) (a : UnitMat N F) := swap h a * swap h (-1 : UnitMat N F)

theorem pair_cost (hc : Cheap f d) (h : i ≠ j) (a : UnitMat N F) :
    f (pair h a) ≤ 6*d := by
  refine (map_mul_le_add f _ _).trans ?_
  linarith [swap_cost hc h a,swap_cost hc h (-1 : UnitMat N F)]

theorem pair_left (h : i ≠ j) (a : UnitMat N F) :
    (pair h a).val * col F N i = col F N i * a.val := by
  rw [pair,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,swap_left]
  simp [swap_right]

theorem pair_right (h : i ≠ j) (a : UnitMat N F) :
    (pair h a).val * col F N j = col F N j * (a⁻¹).val := by
  rw [pair,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,swap_right]
  simp [swap_left]

theorem pair_else (h : i ≠ j) (a : UnitMat N F) {k : B} (hi : i ≠ k) (hj : j ≠ k) :
    (pair h a).val * col F N k = col F N k := by
  rw [pair,SpecialLinearGroup.coe_mul,Matrix.mul_assoc,swap_else h _ hi hj,swap_else h _ hi hj]

end
end Multiplicity.Blocks

