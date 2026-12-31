import Positioning.Frames.Shear
import Mathlib.Analysis.Normed.Group.Seminorm

/-! Block entries of a special linear matrix and the effect of one
arbitrary block row addition. -/
namespace Multiplicity.Blocks
open Finset Words Matrix
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

abbrev Big (B N F : Type) [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F] :=
  CoreGroup (B × N) F

def block (g : Big B N F) (i j : B) : Mat N F := (col F N i)ᵀ * g.val * col F N j

theorem entry (g : Big B N F) (i j : B) (a b : N) :
    block g i j a b = g.val (i,a) (j,b) := by
  rw [block,Frames.col,Frames.col,Frames.inc_mul,Frames.mul_inc]
  rfl

theorem ext {g h : Big B N F} (he : ∀ i j, block g i j = block h i j) : g = h := by
  apply SpecialLinearGroup.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  rw [← entry,← entry,he]

theorem one (i j : B) : block (1 : Big B N F) i j = if i = j then 1 else 0 := by
  rw [block,SpecialLinearGroup.coe_one,Matrix.mul_one]
  split
  · subst i; exact col_self _
  exact col_other ‹_›

theorem mul (g h : Big B N F) (i j : B) :
    block (g*h) i j = ∑ k, block g i k * block h k j := by
  ext a b
  simp only [entry,SpecialLinearGroup.coe_mul,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem same {i j : B} (h : i ≠ j) (u : Mat N F) (g : Big B N F) (k : B) :
    block (shear h u * g) i k = block g i k + u * block g j k := by
  rw [block,SpecialLinearGroup.coe_mul]
  change (col F N i)ᵀ * ((1 + Frames.step i j u) * g.val) * col F N k = _
  simp only [Frames.step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,col_self,block]

theorem other {i j : B} (h : i ≠ j) (u : Mat N F) (g : Big B N F) (k l : B) (hk : k ≠ i) :
    block (shear h u * g) k l = block g k l := by
  rw [block,SpecialLinearGroup.coe_mul]
  change (col F N k)ᵀ * ((1 + Frames.step i j u) * g.val) * col F N l = _
  simp only [Frames.step,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
    ← Matrix.mul_assoc,col_other hk,Matrix.zero_mul,add_zero,block]

end
end Multiplicity.Blocks

