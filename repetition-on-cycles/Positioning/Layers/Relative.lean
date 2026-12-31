import Positioning.Layers.Finite
import Positioning.LocalMix.Projection

/-! Working inside the normalizer of the private group lets us
apply the layers argument even when the sampled labels use only
a small part of the ambient group. -/
namespace Multiplicity.Layers
open Subgroup
open scoped BigOperators Classical commutatorElement
noncomputable section

variable {G K X B J : Type*} [Group G] [Group K] {κ : K →* G} {U : Subgroup G}
  {p d : ℕ}

theorem relative_closure {N : Subgroup G} {Y : Type*} (f : Y → N) {x : N}
    (h : x.val ∈ Subgroup.closure (Set.range fun y => (f y).val)) :
    x ∈ Subgroup.closure (Set.range f) := by
  let D := Subgroup.closure (Set.range f)
  have he : Subgroup.closure (Set.range fun y => (f y).val) ≤ D.map N.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨y,rfl⟩
    exact ⟨_,Subgroup.subset_closure (Set.mem_range_self y),rfl⟩
  obtain ⟨z,hz,hz'⟩ := he h
  exact (show z = x from Subtype.ext hz') ▸ hz

def relative (hk : ∀ g, κ g ∈ normalizer (U : Set G)) :
    K →* normalizer (U : Set G) := κ.codRestrict _ hk

def chain (hk : ∀ g, κ g ∈ normalizer (U : Set G))
    (h : LocalMix.Short U p d) (hr : ∀ x ∈ U, x ∈ differences κ x) : Chain (relative hk) where
  N := (U.subgroupOf (normalizer (U : Set G))).lowerCentralSeries
  normal _ := inferInstance
  h := d+1
  bottom := by
    rw [← Subgroup.map_subtype_inj,map_lowerCentralSeries,
      map_subgroupOf_eq_of_le le_normalizer,h.depth,Subgroup.map_bot]
  sub r := Subgroup.lowerCentralSeries_antitone _ (Nat.zero_le r)
  central r a ha x hx := by
    rw [Subgroup.lowerCentralSeries_succ]
    have hc := (Subgroup.inv_mem _ (commutator_mem_commutator hx ha))
    rwa [commutatorElement_def,show (x*a*x⁻¹*a⁻¹)⁻¹ = a*x*a⁻¹*x⁻¹ by group] at hc
  rigid x hx := by
    apply relative_closure (fun g => x⁻¹ * conj _ (relative hk g) x)
    exact hr _ hx

variable (s : B → K) (a : B × J → G)

def family (hk : ∀ g, κ g ∈ normalizer (U : Set G))
    (h : LocalMix.Short U p d) (hr : ∀ x ∈ U, x ∈ differences κ x)
    (ha : ∀ i, a i ∈ U)
    (hs : ∀ b j k, j ≠ k → a (b,j) ∈ rotations κ ((a (b,j))⁻¹ * a (b,k))) :
    Family (chain hk h hr) B J where
  s := s
  a i := ⟨a i,le_normalizer (ha i)⟩
  inside i := ha i
  separate b j k hjk := by
    apply relative_closure
    exact hs _ _ _ hjk

end
end Multiplicity.Layers

