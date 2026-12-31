import Positioning.Layers.Action
import Positioning.LocalMix.Projection
import Mathlib.GroupTheory.SemidirectProduct

/-! Transporting private estimates into the ambient semidirect product. -/
namespace Multiplicity.Layers
open Subgroup
open scoped BigOperators Classical commutatorElement
noncomputable section

variable {G K X B J : Type*} [Group G] [Group K] {κ : K →* G} {U : Subgroup G}
  {p d : ℕ}

variable {V E : Type*} [Group V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem short_map (h : LocalMix.Short U p d) (f : G →* V) : LocalMix.Short (U.map f) p d where
  exponent := by
    rintro _ ⟨x,hx,rfl⟩
    rw [← map_pow,h.exponent _ hx,map_one]
  depth := by rw [← map_lowerCentralSeries,h.depth,Subgroup.map_bot]

theorem proj_map (π : Rep V E) {f : G →* V} (hf : Function.Injective f)
    (U : Subgroup G) [Fintype U] [Fintype (U.map f)] (x : E) :
    LocalMix.proj π (U.map f) x = LocalMix.proj (π.comp f) U x := by
  symm
  exact avg_equiv (U.equivMapOfInjective f hf).toEquiv _ _ (fun _ => rfl)

theorem spans_map {Y : Type*} (f : G →* V) (x : Y → G) :
    (Subgroup.closure (Set.range x)).map f = Subgroup.closure (Set.range (fun y => f (x y))) := by
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩; exact ⟨_,Set.mem_range_self z,rfl⟩

open SemidirectProduct
variable {α : K →* MulAut G}

theorem conjugate_inl (k : K) (x : G) :
    conj (G ⋊[α] K) (inr k) (inl x) = inl (α k x) := by
  rw [conj_apply,← map_inv,inl_aut]

theorem rotates_inl (x : G) :
    rotations (inr : K →* G ⋊[α] K) (inl x) =
      (Subgroup.closure (Set.range fun k => α k x)).map inl := by
  simp only [rotations,conjugate_inl,spans_map]

theorem differences_inl (x : G) :
    differences (inr : K →* G ⋊[α] K) (inl x) =
      (Subgroup.closure (Set.range fun k => x⁻¹ * α k x)).map inl := by
  simp only [differences,conjugate_inl,spans_map,map_mul,map_inv]

theorem normalizes (hs : ∀ (k : K) x, x ∈ U → α k x ∈ U) (k : K) :
    (inr k : G ⋊[α] K) ∈ normalizer (U.map (inl : G →* G ⋊[α] K)) := by
  have hh (g : K) (v : G ⋊[α] K) (hv : v ∈ U.map inl) : conj _ (inr g) v ∈ U.map inl := by
    obtain ⟨x,hx,rfl⟩ := hv
    rw [conjugate_inl]
    exact mem_map_of_mem _ (hs g x hx)
  rw [mem_normalizer_iff]
  intro v
  refine ⟨hh k v,fun h => ?_⟩
  have he := hh k⁻¹ (conj _ (inr k) v) h
  rwa [map_inv,act_cancel'] at he

end
end Multiplicity.Layers

