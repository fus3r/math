import Positioning.Script.Rich

/-! Lift the second evaluation through the quotient, using one
preimage in the core for each rotation. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

open Residue Models.Tower
variable {T : Tower} {A B M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}

namespace Rich
variable {W : Sample T A M J L ε} {D : Directions A B M} {S : Finset (Op A B)}
    (H : Rich W D S) (R : Region T) (i : ℕ)

def back (r : Option (R.core i).range) : Option (T.K i) := r.map (R.equiv i).symm

theorem spin_lift (r : Option (R.core i).range) (x : R.N i) :
    ∃ z : R.N i, reduce z = shiftBy _ r (reduce x) ∧
      z.val = spin (T.κ i) (back R i r) x.val := by
  cases r with
  | none => exact ⟨1,map_one _,rfl⟩
  | some g =>
    let k := (R.equiv i).symm g
    let a := coreIn (R.good i) (T.stage i).stable k
    have he : reduce a = g.val := congrArg Subtype.val ((R.equiv i).apply_symm_apply g)
    refine ⟨moved a x,?_,rfl⟩
    rw [moved,map_mul,map_mul,map_inv,he]
    rfl

variable {X : Type} (F : Pattern A B (Picks A M J L) X)
    (r : X → Option (R.core i).range) (y : X → R.Q i)

theorem replacement (hm : (H.chart R i).Matches F r y) (a : X)
    (ha : R.Active W i (F.label a)) :
    ∃ z : R.N i, reduce z = y a ∧
    ((Frames.Isolated F a ∧ z.val ∈ H.set i (F.label a)) ∨
      z.val = spin (T.κ i) (back R i (r a)) (inputs (T.κ i) (H.θ i) (W.u i) F a)) := by
  rcases hm.2 a with ⟨h,x,hx,he⟩|he
  · exact ⟨_,he,.inl ⟨h,by rw [R.take_live W _ ha]; exact hx⟩⟩
  obtain ⟨z,hz,hz'⟩ := spin_lift R i (r a) (H.lift R i (F.label a) (F.op a))
  rw [H.reduce_lift] at hz
  rw [H.lift_live R i ha] at hz'
  exact ⟨z,hz.trans he.symm,.inr hz'⟩

theorem absent (hm : (H.chart R i).Matches F r y) (a : X)
    (ha : ¬ R.Active W i (F.label a)) :
    (H.chart R i).entry (F.label a) (F.op a) = 1 ∧ y a = 1 := by
  refine ⟨H.dead R i ha _,?_⟩
  rcases hm.2 a with ⟨_,x,hx,he⟩|he
  · rw [← he,R.take_dead W _ ha,map_one]
  rw [he,H.dead R i ha]
  cases r a <;> simp [shiftBy,moved]

end Rich

end
end Multiplicity.Script

