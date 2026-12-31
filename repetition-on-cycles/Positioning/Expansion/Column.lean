import Positioning.Expansion.Relative

/-! Block columns in the special linear group. A column with a
zero in the pivot row gives a determinant-one update. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words Matrix
open Frames (col col_other col_self)
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime] {c : B}

abbrev Rows (c : B) := {i : B // i ≠ c}

def stack (v : Column (Rows c) N p) : Matrix (B × N) N (ZMod p) :=
  ∑ i : Rows c, col (ZMod p) N i.val * v i

theorem stack_add (v w : Column (Rows c) N p) :
    stack (v+w) = stack v + stack w := by simp [stack,Matrix.mul_add,sum_add_distrib]

theorem stack_single (i : Rows c) (u : Mat N (ZMod p)) :
    stack (Pi.single i u) = col (ZMod p) N i.val * u := by
  rw [stack,sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj,Matrix.mul_zero]),Pi.single_eq_same]

theorem stack_row (i : Rows c) (v : Column (Rows c) N p) :
    (col (ZMod p) N i.val)ᵀ * stack v = v i := by
  rw [stack,Matrix.mul_sum]
  have h (j : Rows c) (_ : j ∈ univ) (hj : j ≠ i) :
      (col (ZMod p) N i.val)ᵀ * (col (ZMod p) N j.val * v j) = 0 := by
    rw [← Matrix.mul_assoc,col_other (show i.val ≠ j.val from
      fun e => hj (Subtype.ext e.symm)),Matrix.zero_mul]
  rw [sum_eq_single_of_mem i (mem_univ _) h,← Matrix.mul_assoc,col_self,Matrix.one_mul]

theorem stack_zero (v : Column (Rows c) N p) : (col (ZMod p) N c)ᵀ * stack v = 0 := by
  rw [stack,Matrix.mul_sum]
  exact sum_eq_zero fun i _ => by rw [← Matrix.mul_assoc,col_other (Ne.symm i.property),
    Matrix.zero_mul]

def group (c : B) (N : Type) [Fintype N] [DecidableEq N] (p : ℕ) [Fact p.Prime] :
    Abelian (Column (Rows c) N p) (CoreGroup (B × N) (ZMod p)) where
  map v := ⟨1 + stack v * (col (ZMod p) N c)ᵀ,by
    rw [det_one_add_mul_comm,stack_zero,add_zero,det_one]⟩
  zero := by
    apply Subtype.ext
    simp [stack]
  add v w := by
    apply Subtype.ext
    let T := (col (ZMod p) N c)ᵀ
    change 1 + stack (v+w) * T = (1 + stack v * T) * (1 + stack w * T)
    unfold T
    rw [stack_add,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_assoc (stack v),← Matrix.mul_assoc (col (ZMod p) N c)ᵀ,stack_zero,
      Matrix.zero_mul,Matrix.mul_zero,add_zero]
    abel

theorem single (i : Rows c) (u : Mat N (ZMod p)) :
    (group c N p).map (Pi.single i u) = Frames.shear i.property u := by
  apply Subtype.ext
  change 1 + stack (Pi.single i u) * (col (ZMod p) N c)ᵀ = _
  rw [stack_single]
  rfl

end
end Multiplicity.Expansion

