import Positioning.Selection.Pairs
import Positioning.Selection.Ready

/-! Block words can be chosen independently of the rank. Each
positive token has one arbitrary shift followed by its block word. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {A B M J L N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p m : ℕ} [Fact p.Prime] {δ ε t : ℝ}

abbrev Word (B : Type) := FreeGroup (Frames.Step B)

def extend (A : Type) : Word B →* Op A B := FreeGroup.lift fun j => FreeGroup.of (.inr j)

omit [Fintype B] [DecidableEq B] in
theorem project_extend (A : Type) (w : Word B) :
    Frames.proj (extend A w) = 1 := by
  have he : Frames.proj.comp (extend (B := B) A) = 1 := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    rw [MonoidHom.comp_apply,extend,FreeGroup.lift_apply_of,Frames.proj,
      FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

def dirs (A : Type) (w : M → Word B) : Directions A B M where
  token j := FreeGroup.of (.inl j.1) * extend A (w j.2)
  symbol j := by
    rw [map_mul,project_extend,mul_one,Frames.proj,FreeGroup.lift_apply_of]
    rfl

abbrev MatPair (N : Type) (p : ℕ) := Bool → Mat N (ZMod p)

def words (w : M → Word B) (X : MatPair N p) (j : M) : K (B × N) p :=
  FreeGroup.lift (Frames.block X) (w j)

omit [Fact p.Prime] in
theorem act_extend (Y : Frames.Base A B N (ZMod p)) (w : Word B) :
    Frames.act Y (extend A w) = FreeGroup.lift (Frames.block Y.2) w := by
  have he : (Frames.act Y).comp (extend A) = FreeGroup.lift (Frames.block Y.2) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    rw [MonoidHom.comp_apply,extend,FreeGroup.lift_apply_of,Frames.act,
      FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun he w

theorem shifts_eq (w : M → Word B) (P : Params A B (Picks A M J L) N (ZMod p)) :
    shifts (dirs A w) P = Population.shiftsAt (words w) P := by
  funext j
  change Frames.act P.1 (FreeGroup.of (.inl j.1) * extend A (w j.2)) = _
  rw [map_mul,act_extend,Frames.act,FreeGroup.lift_apply_of]
  rfl

end
end Multiplicity.Selection

