import Positioning.Script.Lifting
import Positioning.Script.Signed
import Positioning.Script.Freedom

/-! The finite specialization law descends to the normalizer
quotient. Restrict to active labels first, so that the old and new
word have representatives in the domain of reduction. -/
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

theorem descent : (H.chart R i).Rule S := by
  intro X _ F ho r y hm
  let act (j : X) := R.Active W i (F.label j)
  let F' := Frames.restrict F (@Subtype.val X act)
  let u (j : Subtype act) := H.lift R i (F.label j.val) (F.op j.val)
  choose v hv hv' using fun j : Subtype act => H.replacement R i F r y hm j.val j.property
  refine lift_link act reduce u v (fun j => H.reduce_lift R i _ _) hv (H.absent R i F r y hm) ?_
  intro w hw
  rw [reduce_one] at hw ⊢
  change (R.N i).subtype (FreeGroup.lift u w) ∈ _ at hw
  change (R.N i).subtype (FreeGroup.lift v w) ∈ _
  rw [lift_map] at hw ⊢
  have he : (fun j => (R.N i).subtype (u j)) = inputs (T.κ i) (H.θ i) (W.u i) F' :=
    funext fun j => H.lift_live R i j.property _
  rw [he] at hw
  refine H.law i F' (fun j => ho j.val) (fun j => back R i (r j.val))
    (fun a b ha => congrArg (back R i) (hm.1 a.val b.val ha))
    (fun j => (R.N i).subtype (v j)) ?_ (R.D i) (R.good i) w hw
  intro j
  rcases hv' j with ⟨hj,hj'⟩|hj
  · exact .inl ⟨fun a ha => Subtype.ext (hj a.val ha),hj'⟩
  exact .inr hj

variable [Fintype L] [Nonempty L] [Nonempty A] [Nonempty M] [Nonempty J]
  [DecidableEq A] [DecidableEq M] [DecidableEq J]

include H in
theorem local_test (f : Test (Base A M) J) (hs : D.support f ⊆ S) {k : ℕ}
    (hp : ∀ b : Path (Base A M) k, D.places b ⊆ S) :
    (R.trial W).Local Prod.fst ε f (D.radius f) k := by
  apply R.local_test W H.toInputs f (D.radius f) k
  · exact .of_forall fun i => (H.data R i).distinct (H.descent R i) f hs
  · exact .of_forall fun i => (H.data R i).freedom (H.descent R i) f hs hp

end Rich

end
end Multiplicity.Script

