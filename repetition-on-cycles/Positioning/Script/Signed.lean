import Positioning.Script.Rich

/-! Identification of the signed atom, shift, generating set and
old slot tests on the finite quotient. -/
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

theorem oriented (j : Idx A M J) : W.privateStep j i =
    sign j.1.1.2 (moved (T.κ i (H.θ i (D.offset j.1))) (W.u i (.inl (pos j)))) := by
  rw [Sample.privateStep,part,Directions.offset]
  split
  · simp [sign,‹j.1.1.2 = true›]
  rw [← H.shift]
  simp [sign,‹¬ j.1.1.2 = true›,Sample.base,moved,mul_assoc]

theorem atom_eq (j : Idx A M J) :
    reduce (R.mult W i j) = sign j.1.1.2
      ((H.chart R i).entry (.inl (pos j)) (D.offset j.1)) := by
  by_cases h : R.Active W i (.inl (pos j))
  · rw [← H.reduce_lift]
    have he : R.mult W i j =
        sign j.1.1.2 (H.lift R i (.inl (pos j)) (D.offset j.1)) := by
      apply Subtype.ext
      rw [Region.mult,R.take_live W _ h]
      change W.privateStep j i = _
      rw [H.oriented]
      simp only [sign,apply_ite Subtype.val,Subgroup.coe_inv,H.lift_live R i h]
    rw [he]
    simp only [sign,apply_ite reduce,map_inv]
  rw [Region.mult,R.take_dead W _ h,map_one,H.dead R i h]
  simp [sign]

def data : Data D (R.finiteCore W H.toInputs i) ((R.bundle W).old i)
    (R.generators W H.toInputs i) where
  toChart := H.chart R i
  shift j := congrArg (R.core i) (H.shift i j.1)
  atom := H.atom_eq R i
  inputs _ := rfl
  inv j := H.inv_mem R i (.inl j)
  one j := H.one_mem R i (.inl j)
  old l := by
    change reduce (R.oldAt W i l) = 1 ∨ reduce (R.oldAt W i l) = _
    rw [Region.oldAt]
    split
    · right
      rw [map_mul,map_inv]
      rfl
    exact .inl (map_one _)

end Rich

end
end Multiplicity.Script

