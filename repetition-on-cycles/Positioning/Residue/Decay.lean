import Positioning.Residue.Average

/-! Vanishing core averages on a single lifted vector. The orbit
subgroup is strictly outside the exact type when the private
element is nontrivial in the quotient. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)

open Layers

theorem pr_zero {a : T.GroupSeq} (ha : T.Inside a)
    (hn : ∀ᶠ i in along, a i ∉ R.D i) (x : R.X) :
    T.pr (fun i => rotations (T.κ i) (a i)) x = 0 := by
  apply exact_zero x.property (ha.mono fun i hi => (T.stage i).rotated hi)
  intro h
  obtain ⟨i,hi,hi'⟩ := (h.and hn).exists
  apply hi'
  apply hi
  apply Subgroup.subset_closure
  exact ⟨1,by simp⟩

theorem orbit_lift {a : T.GroupSeq} (ha : T.Inside a)
    (hn : ∀ᶠ i in along, a i ∉ R.D i) {f : ∀ i, T.E i} {x : R.X}
    (hx : Lift f (x:T.Point)) :
    Lift (fun i => avg (fun g => T.π i (conj _ (T.κ i g) (a i)) (f i))) 0 := by
  let D i := rotations (T.κ i) (a i)
  let v i := avg (fun g => T.π i (conj _ (T.κ i g) (a i)) (f i))
  have hb : Bdd v := by
    obtain ⟨c,hc⟩ := hx.bdd
    refine ⟨c,hc.mono fun i hi => (norm_avg _).trans (expect_bound fun g => ?_)⟩
    exact (LinearIsometryEquiv.norm_map _ _).le.trans hi
  have he := ((Words.mixing_limit T.n T.d).2.comp T.grows).mul hx.norm
  rw [zero_mul] at he
  have hp := lift_pr D hx
  rw [R.pr_zero ha hn] at hp
  refine ⟨hb,((Lift.mk v hb).eq hp).mpr ?_⟩
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
  exact ha.mono fun i hi => (T.stage i).orbit _ hi _

theorem decay [∀ i, Fintype (R.core i).range]
    {a : ∀ i, R.Q i} (ha : ∀ᶠ i in along, a i ∈ image (R.D i) (T.U i) (T.U i))
    (hn : push a ≠ 1) {f : ∀ i, R.F i} {x : R.X} (hx : R.represents f x) :
    Tendsto (fun i => coreAverage (R.finiteRep i) (R.core i).range (a i) (f i)) along (𝓝 0) := by
  let u i := (raw (a i)).val
  have hu : T.Inside u := ha.mono fun i hi => (private_iff (R.valid i)).mp hi
  have hne : ∀ᶠ i in along, u i ∉ R.D i :=
    (Ultra.neg.mp (mt push_one.mpr hn)).mono fun _ hi => mt raw_one.mpr hi
  have hv := R.orbit_lift hu hne hx
  have hh := Lift.inner (E := T.E) hx hv
  rw [inner_zero_right] at hh
  exact hh.congr' (.of_forall fun i => (R.core_average _ _ _).symm)

end Region

end
end Multiplicity.Residue

