import Positioning.Ultra.Limit
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The group used for an exact summand is a reduced product of
finite normalizer quotients. The filter here is the same one as in
the real Hilbert construction. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}

def trivial (G : ℕ → Type) [∀ i, Group (G i)] : Subgroup (∀ i, G i) where
  carrier := {a | ∀ᶠ i in along, a i = 1}
  one_mem' := .of_forall fun _ => rfl
  mul_mem' := fun {a b} ha hb => (ha.and hb).mono fun i hi => by
    change a i * b i = 1
    rw [hi.1,hi.2,mul_one]
  inv_mem' := fun {a} ha => ha.mono fun i hi => by
    change (a i)⁻¹ = 1
    rw [hi,inv_one]

instance trivial_normal : (trivial G).Normal where
  conj_mem a ha b := ha.mono fun i hi => by
    change b i * a i * (b i)⁻¹ = 1
    rw [hi,mul_one,mul_inv_cancel]

abbrev Product (G : ℕ → Type) [∀ i, Group (G i)] := (∀ i, G i) ⧸ trivial G

def push : (∀ i, G i) →* Product G := QuotientGroup.mk' _

theorem push_surj : Function.Surjective (push (G := G)) := QuotientGroup.mk'_surjective _

theorem push_eq {a b : ∀ i, G i} : push a = push b ↔ ∀ᶠ i in along, a i = b i := by
  rw [← inv_mul_eq_one,← map_inv,← map_mul]
  change ((↑(a⁻¹*b) : Product G) = 1) ↔ _
  rw [QuotientGroup.eq_one_iff]
  exact ⟨fun h => h.mono fun _ e => inv_mul_eq_one.mp e,
    fun h => h.mono fun _ e => inv_mul_eq_one.mpr e⟩

theorem push_one {a : ∀ i, G i} : push a = 1 ↔ ∀ᶠ i in along, a i = 1 :=
  QuotientGroup.eq_one_iff _

theorem push_ne {a b : ∀ i, G i} : push a ≠ push b ↔ ∀ᶠ i in along, a i ≠ b i :=
  (not_congr push_eq).trans Ultra.neg

def internal (D : ∀ i, Subgroup (G i)) : Subgroup (Product G) :=
  (Subgroup.pi Set.univ D).map push

theorem internal_mem {D : ∀ i, Subgroup (G i)} {a : ∀ i, G i} :
    push a ∈ internal D ↔ ∀ᶠ i in along, a i ∈ D i := by
  constructor
  · rintro ⟨b,hb,he⟩
    exact (push_eq.mp he).mono fun i hi => hi ▸ (Subgroup.mem_pi _).mp hb i (Set.mem_univ _)
  · intro h
    let b i := if a i ∈ D i then a i else 1
    refine ⟨b,(Subgroup.mem_pi _).mpr ?_,push_eq.mpr (h.mono fun _ hi => ite_eq_left hi)⟩
    intro i _
    unfold b
    split <;> [assumption;apply Subgroup.one_mem]

theorem internal_all {D : ∀ i, Subgroup (G i)} {P : (i : ℕ) → G i → Prop}
    (h : ∀ a : ∀ i, G i, push a ∈ internal D → ∀ᶠ i in along, P i (a i)) :
    ∀ᶠ i in along, ∀ b ∈ D i, P i b := by
  by_contra hn
  have he : ∀ᶠ i in along, ∃ b ∈ D i, ¬P i b := by
    simpa only [not_forall,exists_prop] using Ultra.neg.mp hn
  have hh (i : ℕ) : ∃ b ∈ D i, (∃ c ∈ D i, ¬P i c) → ¬P i b := by
    by_cases hi : ∃ c ∈ D i, ¬P i c
    · exact ⟨_,hi.choose_spec.1,fun _ => hi.choose_spec.2⟩
    exact ⟨1,(D i).one_mem,fun e => (hi e).elim⟩
  choose b hb hb' using hh
  obtain ⟨i,hi,hi'⟩ := (he.and (h b (internal_mem.mpr (.of_forall hb)))).exists
  exact hb' i hi hi'

theorem internal_surj {D : ∀ i, Subgroup (G i)} (b : internal D) :
    ∃ a : ∀ i, D i, push (fun i => (a i : G i)) = b.val := by
  obtain ⟨a,ha,he⟩ := b.property
  exact ⟨fun i => ⟨a i,(Subgroup.mem_pi _).mp ha i (Set.mem_univ _)⟩,he⟩

end
end Multiplicity.Ultra

