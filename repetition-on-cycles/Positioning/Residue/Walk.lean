import Positioning.Residue.Active

/-! The finite signed walk, its reduced product, and identification
of the latter with the block compression. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

def walkAt (i : ℕ) : Walk (R.Q i) (Base A M) J where
  step b j := reduce (R.full W i (b,j))
  amp b j := if R.Active W i (.inl (pos (b,j))) then 1 else 0
  bound b j := by split <;> simp

theorem revAt (i : ℕ) : (R.walkAt W i).joint.Reversal (flip A M J) where
  equal j := rfl
  inv j hj := by
    have hh : R.Active W i (.inl (pos j)) := by
      by_contra hn
      exact hj (ite_eq_right hn)
    change reduce (R.full W i (flip A M J j)) = (reduce (R.full W i j))⁻¹
    rw [← map_inv]
    apply congrArg reduce
    apply Subtype.ext
    rw [Subgroup.coe_inv,R.full_live W hh,R.full_live W (j := flip A M J j) hh]
    exact step_flip (T.κ i) (W.s i) (W.u i) j

def bundle : Bundle R.Q (Base A M) J L where
  walk := R.walkAt W
  old i l := reduce (R.oldAt W i l)
  amp b j := if W.Live R.D (.inl (pos (b,j))) then 1 else 0
  amps := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun j => ?_
    exact (R.active W (.inl (pos (b,j)))).mono fun i hi => by simp only [walkAt,hi]

def trial [Fintype L] [Nonempty L] : Trial.{0,0,0,0,0} (Base A M) J :=
  (R.bundle W).trial R.rep

theorem trial_rev : (R.bundle W).joint.joint.Reversal (flip A M J) :=
  (R.bundle W).reversal _ (R.revAt W)

theorem letter_action (j : Idx A M J) (x : R.X) (h : W.Live R.D (.inl (pos j))) :
    (R.rep ((R.bundle W).joint.step j.1 j.2) x : T.Point) = T.act (W.letter j) x := by
  have he : T.act (R.includeSeq (fun i => R.full W i j)) = T.act (W.letter j) :=
    action_congr T.π ((R.active W _).mono fun _ hi => R.full_live W (hi.mpr h))
  rw [← he]
  exact R.act (fun i => R.full W i j) x

theorem trim (j : Idx A M J) (x : R.X) :
    (↑((R.bundle W).joint.amp j.1 j.2 • R.rep ((R.bundle W).joint.step j.1 j.2) x) : T.Point)
      = W.trim R.D j x := by
  rw [Sample.trim]
  change ((↑((if W.Live R.D (.inl (pos j)) then (1:ℝ) else 0) •
    R.rep ((R.bundle W).joint.step j.1 j.2) x) : T.Point)) = _
  split
  · rw [one_smul]; apply R.letter_action W j x ‹_›
  · simp

theorem walk_eq (x : R.X) :
    (((R.bundle W).joint.op R.rep x : R.X) : T.Point) = W.block R.D x := by
  rw [Sample.block,avg_prod]
  simp only [Walk.op,expansion,avg,Submodule.coe_smul_of_tower,Submodule.coe_sum]
  exact congrArg (_ • ·) (sum_congr rfl fun b _ =>
    congrArg (_ • ·) (sum_congr rfl fun j _ => R.trim W (b,j) x))

theorem slot_action (l : L) (x : R.X) (h : W.Survives R.D l) :
    (R.rep ((R.bundle W).tests l) x : T.Point) = T.act (W.pair l) x := by
  have he : T.act (R.includeSeq (fun i => R.oldAt W i l)) = T.act (W.pair l) :=
    action_congr T.π ((R.both W _).mono fun _ hi => R.old_live W (hi.mpr h))
  rw [← he]
  exact R.act (fun i => R.oldAt W i l) x

theorem slot_ne {l : L} (h : W.Survives R.D l) : (R.bundle W).tests l ≠ 1 := by
  intro he
  obtain ⟨i,hi,hi'⟩ := ((R.both W l).and (push_one.mp he)).exists
  exact R.old_ne W (hi.mpr h) hi'

end Region

end
end Multiplicity.Residue

