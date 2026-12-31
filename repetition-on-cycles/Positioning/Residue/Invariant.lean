import Positioning.Residue.Group
import Positioning.Models.Projection

/-! The quotient acts isometrically on the finite invariant space.
Larger types can still occur in this space at a finite prime. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E : Type} [Group G] [Group K] {D U : Subgroup G} {κ : K →* G}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (π : Rep G E)

def restrictIso (V : Submodule ℝ E) (h : ∀ g, ∀ x ∈ V, π g x ∈ V) (g : G) :
    V ≃ₗᵢ[ℝ] V where
  toFun x := ⟨π g x,h g _ x.property⟩
  invFun x := ⟨π g⁻¹ x,h g⁻¹ _ x.property⟩
  left_inv x := Subtype.ext (show π g⁻¹ (π g x) = x by rw [← action,inv_mul_cancel,map_one]; rfl)
  right_inv x := Subtype.ext (show π g (π g⁻¹ x) = x by rw [← action,mul_inv_cancel,map_one]; rfl)
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' c x := Subtype.ext (map_smul (π g) c (x:E))
  norm_map' x := (π g).norm_map x

def restriction (V : Submodule ℝ E) (h : ∀ g, ∀ x ∈ V, π g x ∈ V) : Rep G V where
  toFun := restrictIso π V h
  map_mul' g u := LinearIsometryEquiv.ext fun x => Subtype.ext (action π g u x)
  map_one' := LinearIsometryEquiv.ext fun x =>
    Subtype.ext (show π 1 x = x by rw [map_one]; rfl)

def fixed (D : Subgroup G) : Submodule ℝ E where
  carrier := {x | ∀ d ∈ D, π d x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy d hd := by rw [map_add,hx d hd,hy d hd]
  smul_mem' c x hx d hd := by rw [map_smul,hx d hd]

theorem fixed_iff {x : E} : x ∈ fixed π D ↔ ∀ d ∈ D, π d x = x := Iff.rfl

theorem fixed_stable (g : domain D U) (x : E) (hx : x ∈ fixed π D) :
    π g x ∈ fixed π D := by
  intro d hd
  have hh := (mem_normalizer_iff.mp
    ((normalizer (D : Set G)).inv_mem g.property.1) d).mp hd
  rw [inv_inv] at hh
  rw [← action,show d * g.val = g.val * (g.val⁻¹ * d * g.val) by group,action,hx _ hh]

def down (D U : Subgroup G) : Rep (domain D U) (fixed π D) :=
  restriction (π.comp (domain D U).subtype) _ (fixed_stable π)

def repAt (D U : Subgroup G) : Rep (GroupAt D U) (fixed π D) :=
  QuotientGroup.lift _ (down π D U) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    exact LinearIsometryEquiv.ext fun x => Subtype.ext (x.property g hg))

theorem rep_reduce (g : domain D U) (x : fixed π D) :
    (repAt π D U (reduce g) x : E) = π g x := rfl

theorem rep_raw (a : GroupAt D U) (x : fixed π D) :
    (repAt π D U a x : E) = π (raw a) x := by
  rw [← rep_reduce π,reduce_raw]

end
end Multiplicity.Residue

