import Positioning.Ultra.Maps

/-! Isometric action of the direct product. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f g : ∀ i, E i}
variable {x y z : Space E}
variable {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, Rep (G i) (E i))

theorem actionMaps (a : ∀ i, G i) : Maps (fun i x => π i (a i) x) where
  add _ _ _ := map_add _ _ _
  smul _ _ _ := map_smul _ _ _
  norm _ _ := (LinearIsometryEquiv.norm_map _ _).le

theorem act_mul (a b : ∀ i, G i) (x : Space E) :
    (actionMaps π (a*b)).val x = (actionMaps π a).val ((actionMaps π b).val x) := by
  refine ((actionMaps π _).lift (represents x)).unique ?_
  exact ((actionMaps π a).lift ((actionMaps π b).lift (represents x))).congr
    (.of_forall fun i => (action (π i) (a i) (b i) _).symm)

theorem act_one (x : Space E) : (actionMaps π 1).val x = x := by
  refine ((actionMaps π _).lift (represents x)).unique ((represents x).congr ?_)
  exact .of_forall fun i => by simp

def actEquiv (a : ∀ i, G i) : Space E ≃ₗᵢ[ℝ] Space E where
  toLinearMap := (actionMaps π a).lin
  invFun := (actionMaps π a⁻¹).val
  left_inv x := by
    change (actionMaps π a⁻¹).val ((actionMaps π a).val x) = _
    rw [← act_mul,inv_mul_cancel,act_one]
  right_inv x := by
    change (actionMaps π a).val ((actionMaps π a⁻¹).val x) = _
    rw [← act_mul,mul_inv_cancel,act_one]
  norm_map' x := by
    apply tendsto_nhds_unique_of_eventuallyEq (((actionMaps π a).lift (represents x)).norm)
      (represents x).norm
    exact .of_forall fun i => LinearIsometryEquiv.norm_map _ _

def actionRep : Rep (∀ i, G i) (Space E) where
  toFun := actEquiv π
  map_mul' a b := LinearIsometryEquiv.ext (act_mul π a b)
  map_one' := LinearIsometryEquiv.ext (act_one π)

theorem Lift.action (a : ∀ i, G i) (h : Lift f x) :
    Lift (fun i => π i (a i) (f i)) (actionRep π a x) :=
  (actionMaps π a).lift h

theorem action_congr {a b : ∀ i, G i} (h : ∀ᶠ i in along, a i = b i) :
    actionRep π a = actionRep π b := by
  ext x
  exact ((represents x).action π a).unique (((represents x).action π b).congr
    (h.mono fun i hi => by rw [hi]))

end
end Multiplicity.Ultra

