import Positioning.Expansion.Column

/-! A simultaneous shear acts by the column operation used in
the frequency count. Disjoint summands multiply exactly. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words Matrix
open Frames (col col_other col_self)
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime] {c : B}

def parallel (j : Rows c) (r : Column (Rows c) N p) (h : r j = 0) : CoreGroup (B × N) (ZMod p) :=
  ⟨1 + stack r * (col (ZMod p) N j.val)ᵀ,by
    rw [det_one_add_mul_comm,stack_row,h,add_zero,det_one]⟩

theorem parallel_zero (j : Rows c) : parallel (p := p) (N := N) j 0 rfl = 1 := by
  apply Subtype.ext
  simp [parallel,stack]

theorem parallel_add (j : Rows c) (r s : Column (Rows c) N p) (h : r j = 0) (k : s j = 0) :
    parallel j (r+s) (by simp [h,k]) = parallel j r h * parallel j s k := by
  apply Subtype.ext
  let T := (col (ZMod p) N j.val)ᵀ
  change 1 + stack (r+s) * T = (1 + stack r * T) * (1 + stack s * T)
  unfold T
  rw [stack_add,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_assoc (stack r),← Matrix.mul_assoc (col (ZMod p) N j.val)ᵀ,stack_row,k,
    Matrix.zero_mul,Matrix.mul_zero,add_zero]
  abel

theorem parallel_single {i j : Rows c} (hne : i ≠ j) (u : Mat N (ZMod p)) :
    parallel j (Pi.single i u) (Pi.single_eq_of_ne hne.symm _) =
      Frames.shear (show i.val ≠ j.val from fun he => hne (Subtype.ext he)) u := by
  apply Subtype.ext
  change 1 + stack (Pi.single i u) * (col (ZMod p) N j.val)ᵀ = _
  rw [stack_single]
  rfl

theorem stack_spread (j : Rows c) (r v : Column (Rows c) N p) :
    stack (spread j r v) = stack v + stack r * v j := by
  simp only [stack,spread,Matrix.mul_add,sum_add_distrib,Matrix.sum_mul,Matrix.mul_assoc]

theorem parallel_moves (j : Rows c) (r v : Column (Rows c) N p) (h : r j = 0) :
    parallel j r h * (group c N p).map v =
      (group c N p).map (spread j r v) * parallel j r h := by
  apply Subtype.ext
  let T := (col (ZMod p) N j.val)ᵀ
  let Y := (col (ZMod p) N c)ᵀ
  change (1 + stack r * T) * (1 + stack v * Y) =
    (1 + stack (spread j r v) * Y) * (1 + stack r * T)
  have he : T * stack v = v j := stack_row j v
  have hh : Y * stack r = 0 := stack_zero r
  simp only [stack_spread,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_assoc,← Matrix.mul_assoc T (stack v),← Matrix.mul_assoc Y (stack r),
    he,hh,Matrix.zero_mul,Matrix.mul_zero,add_zero]
  abel

end
end Multiplicity.Expansion

