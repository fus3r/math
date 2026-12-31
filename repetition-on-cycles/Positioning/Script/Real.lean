import Positioning.Script.Law

/-! Generators and rotations in the concrete word group. Here the
private input set consists of *all* symmetrized triples. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

open Words
variable {N T X : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
  [DecidableEq T] {p m : ℕ} [Fact p.Prime]

def gen (m : ℕ) (i : T) (x : Triple N (ZMod p)) := embed m T N p (Frames.entry m i x)

def opts (m : ℕ) (N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] (i : T) :=
  Set.range (gen (N := N) (p := p) m i)

@[simp] theorem gen_zero (i : T) : gen m i (0 : Triple N (ZMod p)) = 1 := by
  rw [gen,Frames.entry_zero,map_one]

theorem gen_inv (h : CharOK (ZMod p) m) (i : T) (x : Triple N (ZMod p)) :
    (gen m i x)⁻¹ = gen m i (-x) := by
  rw [gen,gen,← map_inv,Frames.entry,Frames.entry,map_neg,atom,atom,
    letter_inv h,coord_neg]

theorem gen_rotate (g : CoreGroup N (ZMod p)) (i : T) (x : Triple N (ZMod p)) :
    moved (root m T N p g) (gen m i x) = gen m i (Frames.push g.val x) := by
  rw [gen,gen,← Frames.rotate_entry g]
  exact Layers.conjugate_inl _ _

def turn : Option (CoreGroup N (ZMod p)) → Matrix N N (ZMod p)
  | none => 0
  | some g => g.val

theorem gen_spin (g : Option (CoreGroup N (ZMod p))) (i : T) (x : Triple N (ZMod p)) :
    spin (root m T N p) g (gen m i x) = gen m i (Frames.push (turn g) x) := by
  cases g with
  | none => rw [turn,Frames.push_zero,gen_zero]; rfl
  | some g => exact gen_rotate g _ _

theorem gen_eval (label : X → T) (v : X → Triple N (ZMod p)) (w : FreeGroup X) :
    FreeGroup.lift (fun j => gen m (label j) (v j)) w =
      embed m T N p (Frames.eval m label v w) :=
  (lift_map (embed m T N p) (fun j => Frames.entry m (label j) (v j)) w).symm

theorem inputs_eq (P : Frames.Params A B I N (ZMod p)) (label : I → T)
    (D : Pattern A B I X) :
    inputs (root m T (B × N) p) (Frames.act P.1) (fun i => gen m (label i) (P.2 i)) D =
      fun j => gen m ((label ∘ D.label) j) (Frames.moved D P j) := by
  funext j
  exact gen_rotate _ _ _

end
end Multiplicity.Script

