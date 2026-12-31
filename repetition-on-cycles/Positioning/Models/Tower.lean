import Positioning.Models.Projection
import Positioning.Ultra.Complete

/-! A sequence of finite models, with fixed class, dimension and rank
bounds. The prime tends to infinity along the chosen filter. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


structure Tower where
  p : ℕ → ℕ
  d : ℕ
  n : ℕ
  r : ℕ
  G : ℕ → Type
  K : ℕ → Type
  E : ℕ → Type
  [group : ∀ i, Group (G i)]
  [coreGroup : ∀ i, Group (K i)]
  [finite : ∀ i, Fintype (G i)]
  [coreFinite : ∀ i, Fintype (K i)]
  [normed : ∀ i, NormedAddCommGroup (E i)]
  [inner : ∀ i, InnerProductSpace ℝ (E i)]
  [fin : ∀ i, FiniteDimensional ℝ (E i)]
  κ : ∀ i, K i →* G i
  U : ∀ i, Subgroup (G i)
  π : ∀ i, Rep (G i) (E i)
  stage : ∀ i, Stage (p i) d n r (κ i) (U i) (π i)
  grows : Tendsto p along atTop

attribute [instance] Tower.group Tower.coreGroup Tower.finite Tower.coreFinite
  Tower.normed Tower.inner Tower.fin

namespace Tower
variable (T : Tower)
abbrev Point := Space T.E
abbrev Place := ∀ i, Subgroup (T.G i)
abbrev GroupSeq := ∀ i, T.G i
abbrev CoreSeq := ∀ i, T.K i

def incl : T.CoreSeq →* T.GroupSeq where
  toFun k i := T.κ i (k i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

def act : Rep T.GroupSeq T.Point := actionRep T.π

def Valid (D : T.Place) := ∀ᶠ i in along, D i ≤ T.U i
def Stable (D : T.Place) := ∀ᶠ i in along, Good (T.κ i) (D i)
def Inside (a : T.GroupSeq) := ∀ᶠ i in along, a i ∈ T.U i
def Preserving (a : T.GroupSeq) := ∀ᶠ i in along, a i ∈ normalizer (T.U i : Set (T.G i))
def Carries (a : T.GroupSeq) (D : T.Place) : T.Place := fun i => move _ (a i) (D i)
def Below (A B : T.Place) := ∀ᶠ i in along, A i ≤ B i

theorem prMaps (D : T.Place) : Maps (fun i => project (T.π i) (D i)) where
  add i x y := by simp only [project,LocalMix.proj,map_add,avg_add]
  smul i c x := by simp only [project,LocalMix.proj,map_smul,avg_smul]
  norm i := proj_bound _ _

def pr (D : T.Place) : T.Point →L[ℝ] T.Point := (T.prMaps D).op

variable {T} {A B D : T.Place} {x y : T.Point} {f : ∀ i, T.E i}

theorem lift_pr (D : T.Place) (h : Lift f x) :
    Lift (fun i => project (T.π i) (D i) (f i)) (T.pr D x) :=
  (T.prMaps D).apply h

theorem lift_act (a : T.GroupSeq) (h : Lift f x) :
    Lift (fun i => T.π i (a i) (f i)) (T.act a x) :=
  h.action _ _

theorem pr_bound (D : T.Place) (x : T.Point) : ‖T.pr D x‖ ≤ ‖x‖ := (T.prMaps D).bound x

theorem pr_symm (D : T.Place) (x y : T.Point) : ⟪T.pr D x,y⟫ = ⟪x,T.pr D y⟫ :=
  tendsto_nhds_unique_of_eventuallyEq ((lift_pr D (represents x)).inner (represents y))
    ((represents x).inner (lift_pr D (represents y))) (.of_forall fun _ => proj_symm _ _ _ _)

theorem pr_eq (h : ∀ᶠ i in along, A i = B i) : T.pr A = T.pr B := by
  apply ContinuousLinearMap.ext
  intro x
  exact (lift_pr A (represents x)).unique
    ((lift_pr B (represents x)).congr (h.mono fun i hi => by rw [hi]))

theorem pr_bot (x : T.Point) : T.pr ⊥ x = x :=
  (lift_pr _ (represents x)).unique ((represents x).congr (.of_forall fun _ => (proj_bot _ _).symm))

theorem pr_move (D : T.Place) (a : T.GroupSeq) (x : T.Point) :
    T.pr (T.Carries a D) (T.act a x) = T.act a (T.pr D x) :=
  (lift_pr _ (lift_act _ (represents x))).unique
    ((lift_act _ (lift_pr _ (represents x))).congr (.of_forall fun _ => (proj_move _ _ _ _).symm))

theorem pr_holds {a : T.GroupSeq} (ha : ∀ᶠ i in along, a i ∈ D i) (x : T.Point) :
    T.act a (T.pr D x) = T.pr D x :=
  (lift_act a (lift_pr D (represents x))).unique
    ((lift_pr D (represents x)).congr (ha.mono fun _ hi => (proj_invariant _ _ _ hi).symm))

end Tower

end
end Multiplicity.Models

