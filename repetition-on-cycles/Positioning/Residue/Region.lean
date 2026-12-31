import Positioning.Residue.Invariant
import Positioning.Models.Selection
import Positioning.Ultra.Trial

/-! Select representatives of a good exact type at every prime and
factor its limiting representation through the normalizer quotients. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower

variable {T : Tower}

structure Region (T : Tower) where
  D : T.Place
  valid : ∀ i, D i ≤ T.U i
  good : ∀ i, Good (T.κ i) (D i)

theorem region {D : T.Place} (hd : T.Valid D) (hs : T.Stable D) :
    ∃ R : Region T, ∀ᶠ i in along, R.D i = D i := by
  let P (i : ℕ) := D i ≤ T.U i ∧ Good (T.κ i) (D i)
  let A (i : ℕ) : Subgroup (T.G i) := if P i then D i else ⊥
  refine ⟨⟨A,?_,?_⟩,(hd.and hs).mono fun _ hi => ite_eq_left hi⟩
  · intro i
    unfold A
    split
    · exact (show P i from by assumption).1
    exact bot_le
  · intro i
    unfold A
    split
    · exact (show P i from by assumption).2
    exact fun k => by change move _ _ ⊥ = ⊥; rw [move_def,Subgroup.map_bot]

namespace Region
variable (R : Region T)

abbrev Q (i : ℕ) := GroupAt (R.D i) (T.U i)
abbrev F (i : ℕ) := fixed (T.π i) (R.D i)
abbrev N (i : ℕ) := domain (R.D i) (T.U i)
abbrev X := T.exactAt R.D

theorem ok : T.Valid R.D := .of_forall R.valid
theorem stable : T.Stable R.D := .of_forall R.good

def finiteRep (i : ℕ) : Rep (R.Q i) (R.F i) := repAt (T.π i) _ _

def includeSeq : (∀ i, R.N i) →* T.GroupSeq where
  toFun g i := g i
  map_mul' _ _ := rfl
  map_one' := rfl

def reduceSeq : (∀ i, R.N i) →* Product R.Q :=
  push.comp (MonoidHom.pi fun i => reduce.comp (Pi.evalMonoidHom _ i))

theorem reduceSeq_onto : Function.Surjective R.reduceSeq := by
  intro a
  obtain ⟨a,rfl⟩ := push_surj a
  exact ⟨fun i => raw (a i),push_eq.mpr (.of_forall fun _ => reduce_raw _)⟩

def exactRep : Rep (∀ i, R.N i) R.X :=
  restriction (T.act.comp R.includeSeq) R.X (fun a _ hx =>
    exact_stays hx (.of_forall fun i => (a i).property.1) (.of_forall fun i => (a i).property.2))

theorem kernel : R.reduceSeq.ker ≤ R.exactRep.ker := by
  intro a ha
  have hh : ∀ᶠ i in along, (a i).val ∈ R.D i :=
    (push_one.mp ha).mono fun _ hi => reduce_one.mp hi
  exact MonoidHom.mem_ker.mpr (LinearIsometryEquiv.ext fun x => Subtype.ext
    (exact_invariant R.ok x.property (a := R.includeSeq a) hh))

def rep : Rep (Product R.Q) R.X :=
  MonoidHom.liftOfRightInverse R.reduceSeq _ (Function.rightInverse_surjInv R.reduceSeq_onto) ⟨R.exactRep,R.kernel⟩

theorem act (a : ∀ i, R.N i) (x : R.X) :
    (R.rep (R.reduceSeq a) x : T.Point) = T.act (R.includeSeq a) x := by
  rw [rep,MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem act_raw (a : ∀ i, R.Q i) (x : R.X) :
    (R.rep (push a) x : T.Point) = T.act (fun i => (raw (a i)).val) x := by
  have hh := R.act (fun i => raw (a i)) x
  rw [show R.reduceSeq (fun i => raw (a i)) = push a from
    push_eq.mpr (.of_forall fun _ => reduce_raw _)] at hh
  exact hh

end Region

end
end Multiplicity.Residue

