import Positioning.Residue.Active

/-! A local central filtration descends to the normalizer quotient,
even when some of the generators of the local group are deleted. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E : Type} [Group G] [Group K] {D U : Subgroup G} {κ : K →* G}

theorem image_bot (D U : Subgroup G) : image D U ⊥ = ⊥ := by simp [image]

theorem layer_normalizes {g : G} {H : Subgroup G} (h : g ∈ normalizer (H : Set G)) (n : ℕ) :
    g ∈ normalizer (H.lowerCentralSeries n : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq,Subgroup.map_lowerCentralSeries,
    mem_normalizer_iff_map_conj_eq.mp h]

theorem image_preserves {g : domain D U} {H : Subgroup G}
    (h : g.val ∈ normalizer (H : Set G)) : Preserves (image D U H) (reduce g) := by
  have he (b : domain D U) (hb : b.val ∈ normalizer (H : Set G))
      (x : GroupAt D U) (hx : x ∈ image D U H) : transport (reduce b) x ∈ image D U H := by
    obtain ⟨a,ha,rfl⟩ := hx
    rw [transport,← map_inv,← map_mul,← map_mul]
    apply mem_image
    have hh := (mem_normalizer_iff.mp ((normalizer (H : Set G)).inv_mem hb) a.val).mp ha
    simpa only [inv_inv,Subgroup.coe_mul,Subgroup.coe_inv] using hh
  intro x
  refine ⟨fun hx => ?_,he g h _⟩
  have hi := he g⁻¹ ((normalizer (H : Set G)).inv_mem h) _ hx
  simpa only [map_inv,← transport_mul,mul_inv_cancel,transport_one] using hi

theorem image_central (H : Subgroup G) (r : ℕ) {x y : GroupAt D U}
    (hx : x ∈ image D U (H.lowerCentralSeries r)) (hy : y ∈ image D U H) :
    x⁻¹ * y * x * y⁻¹ ∈ image D U (H.lowerCentralSeries (r+1)) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
  apply mem_image
  have hh := Subgroup.commutator_mem_commutator
    ((H.lowerCentralSeries r).inv_mem (show a.val ∈ H.lowerCentralSeries r from ha))
    (show b.val ∈ H from hb)
  simpa only [Subgroup.lowerCentralSeries_succ,commutatorElement_def,inv_inv,
    Subgroup.coe_mul,Subgroup.coe_inv] using hh

open Models.Tower
variable {T : Tower} {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}

structure Local (W : Sample T A M J L ε) (d : ℕ) where
  group : ∀ i, L → Subgroup (T.G i)
  sample : ∀ i l j, W.D i (.inl j) ≤ group i l
  old : ∀ i l s, W.D i (.inr (l,s)) ≤ group i l
  stable : ∀ i l k, T.κ i k ∈ normalizer (group i l : Set (T.G i))
  stops : ∀ i l, (group i l).lowerCentralSeries d = ⊥

end
end Multiplicity.Residue

