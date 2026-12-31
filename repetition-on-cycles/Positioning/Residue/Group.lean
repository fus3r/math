import Positioning.Models.Stabilizer
import Positioning.Ultra.Group
import Positioning.Multiplicity.Series

/-! The finite normalizer quotient. Only elements preserving the
private part are retained. The kernel consists of the retained elements
of the type subgroup. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E : Type} [Group G] [Group K] {D U : Subgroup G} {κ : K →* G}

def domain (D U : Subgroup G) := normalizer (D : Set G) ⊓ normalizer (U : Set G)

instance normal : (D.subgroupOf (domain D U)).Normal where
  conj_mem _ hn g := (mem_normalizer_iff.mp g.property.1 _).mp hn

abbrev GroupAt (D U : Subgroup G) := (domain D U) ⧸ D.subgroupOf (domain D U)

def reduce : domain D U →* GroupAt D U := QuotientGroup.mk' _

theorem reduce_surj : Function.Surjective (reduce (D := D) (U := U)) :=
  QuotientGroup.mk'_surjective _

theorem reduce_one {x : domain D U} : reduce x = 1 ↔ x.val ∈ D :=
  QuotientGroup.eq_one_iff _

theorem reduce_eq {x y : domain D U} : reduce x = reduce y ↔ x.val⁻¹*y.val ∈ D :=
  QuotientGroup.eq

def raw (x : GroupAt D U) : domain D U := (reduce_surj x).choose

@[simp] theorem reduce_raw (x : GroupAt D U) : reduce (raw x) = x :=
  (reduce_surj x).choose_spec

theorem raw_one {x : GroupAt D U} : x = 1 ↔ (raw x).val ∈ D := by
  rw [← reduce_one,reduce_raw]

def image (D U H : Subgroup G) := (H.subgroupOf (domain D U)).map reduce

theorem mem_image {H : Subgroup G} {x : domain D U} (hx : x.val ∈ H) : reduce x ∈ image D U H :=
  Subgroup.mem_map_of_mem reduce hx

theorem image_le {H L : Subgroup G} (h : H ≤ L) : image D U H ≤ image D U L :=
  Subgroup.map_mono (subgroupOf_mono _ h)

theorem private_iff (hd : D ≤ U) {x : GroupAt D U} :
    x ∈ image D U U ↔ (raw x).val ∈ U := by
  constructor
  · rintro ⟨a,ha,he⟩
    have hh := hd (reduce_eq.mp (he.trans (reduce_raw _).symm))
    simpa only [mul_inv_cancel_left] using U.mul_mem (show a.val ∈ U from ha) hh
  · intro hx
    simpa only [reduce_raw] using mem_image hx

theorem private_normal (x : GroupAt D U) {y : GroupAt D U} (hy : y ∈ image D U U) :
    transport x y ∈ image D U U := by
  obtain ⟨g,rfl⟩ := reduce_surj x
  obtain ⟨a,ha,rfl⟩ := hy
  rw [transport,← map_inv,← map_mul,← map_mul]
  apply mem_image
  have hh := (mem_normalizer_iff.mp ((normalizer (U : Set G)).inv_mem g.property.2) a.val).mp ha
  simpa only [inv_inv,Subgroup.coe_mul,Subgroup.coe_inv] using hh

def coreIn (hd : Good κ D) (hu : ∀ k, κ k ∈ normalizer (U : Set G)) : K →* domain D U :=
  κ.codRestrict _ (fun k => ⟨hd.stable k,hu k⟩)

def into (hd : Good κ D) (hu : ∀ k, κ k ∈ normalizer (U : Set G)) : K →* GroupAt D U :=
  reduce.comp (coreIn hd hu)

theorem injective (hd : Good κ D) (hu : ∀ k, κ k ∈ normalizer (U : Set G))
    (hf : ∀ k, κ k ∈ U → k = 1) (hle : D ≤ U) : Function.Injective (into hd hu) := by
  rw [← MonoidHom.ker_eq_bot_iff,eq_bot_iff]
  intro k hk
  exact Subgroup.mem_bot.mpr (hf k (hle (reduce_one.mp hk)))

end
end Multiplicity.Residue

