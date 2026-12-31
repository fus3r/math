import Positioning.LocalMix.Projection

/-! A proper subgroup can be separated by a scalar character. We use
maximal subgroups of finite nilpotent groups, so no Lie subalgebras or
logarithms are needed. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open Subgroup

def cyclic (g : G) (hg : g^p = 1) : Multiplicative (ZMod p) →* G where
  toFun t := g^t.toAdd.val
  map_one' := by change g^(0:ZMod p).val = _; simp
  map_mul' a b := cycle_add hg _ _

theorem cyclic_injective {g : G} (hg : g^p = 1) (hne : g ≠ 1) :
    Function.Injective (cyclic g hg) := by
  intro i j hh
  apply Multiplicative.toAdd.injective
  apply ZMod.val_injective
  apply pow_injOn_Iio_orderOf (x := g) _ _ hh
  · rw [Set.mem_Iio,orderOf_eq_prime hg hne]; apply ZMod.val_lt
  · rw [Set.mem_Iio,orderOf_eq_prime hg hne]; apply ZMod.val_lt

theorem separate_coatom (he : ∀ a : G, a^p = 1) {D : Subgroup G} (hd : IsCoatom D) [D.Normal] :
    ∃ χ : G → ZMod p, (∀ a b, χ (a*b) = χ a + χ b) ∧ (∀ a ∈ D, χ a = 0) ∧ ∃ a, χ a ≠ 0 := by
  obtain ⟨g,hg⟩ := not_forall.mp (mt (eq_top_iff' D).mpr hd.ne_top)
  let q := QuotientGroup.mk' D
  have hn : q g ≠ 1 := mt (QuotientGroup.eq_one_iff _).mp hg
  have hp : q g ^ p = 1 := by rw [← map_pow,he,map_one]
  let f := cyclic (q g) hp
  have htop : f.range.comap q = ⊤ := by
    apply hd.lt_iff.mp
    refine lt_of_le_not_ge (fun x hx => ?_) (fun hh => hg (hh ?_))
    · rw [mem_comap,show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
      exact f.range.one_mem
    · refine ⟨Multiplicative.ofAdd 1,?_⟩
      change q g ^ (1:ZMod p).val = q g
      rw [ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt,pow_one]
  have hsur : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective D x
    exact show y ∈ f.range.comap q from (eq_top_iff' _).mp htop y
  let e := (MulEquiv.ofBijective f ⟨cyclic_injective hp hn,hsur⟩).symm
  refine ⟨fun x => (e (q x)).toAdd,?_,?_,g,?_⟩
  · intro a b; dsimp only; rw [map_mul,map_mul]; rfl
  · intro a ha; dsimp only; rw [show q a = 1 from (QuotientGroup.eq_one_iff _).mpr ha,map_one]; rfl
  · intro hh
    apply hn; apply e.injective
    rw [map_one]; exact Multiplicative.toAdd.injective hh

theorem separate [Finite G] {H : Subgroup G} {d : ℕ} (h : Short H p d)
    {D : Subgroup H} (hd : D ≠ ⊤) :
    ∃ χ : H → ZMod p, (∀ a b, χ (a*b) = χ a + χ b) ∧ (∀ a ∈ D, χ a = 0) ∧ ∃ a, χ a ≠ 0 := by
  obtain ⟨L,hl,hD⟩ := (eq_top_or_exists_le_coatom D).resolve_left hd
  let _ := (isNilpotent_iff_lowerCentralSeries H).mpr ⟨_,h.depth⟩
  let _ := NormalizerCondition.normal_of_coatom L Group.normalizerCondition_of_isNilpotent hl
  obtain ⟨χ,hχ,hh,hx⟩ := separate_coatom h.subtype hl
  exact ⟨χ,hχ,fun _ ha => hh _ (hD ha),hx⟩

end
end Multiplicity.LocalMix
