import Positioning.Cayley.Gaps
import Mathlib.GroupTheory.Solvable
import Mathlib.Data.Fintype.Prod

/-! Two order obstructions for minimal generating sets. A 2-minimal set of
d generators needs at least 2^(2^(d-1)) group elements, and a 4-minimal one
needs derived length at least d. All inductions take place in the ambient group. -/
namespace Cayley
open Finset Subgroup
open scoped commutatorElement Classical
variable {G I : Type*} [Group G] {s : I → G} {J : Finset I} {i : I}

def generated (s : I → G) (J : Finset I) : Subgroup G :=
  closure (s '' (J : Set I))

theorem mem_generated (s : I → G) (hi : i ∈ J) : s i ∈ generated s J :=
  subset_closure ⟨i,hi,rfl⟩

theorem generated_mono {A B : Finset I} (s : I → G) (h : A ⊆ B) :
    generated s A ≤ generated s B :=
  closure_mono (Set.image_mono h)

theorem generated_le_omit (s : I → G) (hi : i ∉ J) :
    generated s J ≤ omitGen s i :=
  closure_mono (Set.image_mono fun _ hj he => hi (he ▸ hj))

variable [DecidableEq I]

theorem Minimal.noncommuting (h : Minimal 2 s) {j : I} (hne : j ≠ i) :
    ¬ Commute (s i) (s j) := by
  intro hc
  apply h.nontrivial j
  apply h.separation (mem_omitGen hne)
  rw [hc.eq, mul_inv_cancel_right]
  exact mem_omitGen hne

/-- Each new generator embeds two independent copies of the previous
subgroup into the enlarged one via (x,y) ↦ x sᵢ y. -/
theorem Minimal.square_growth [Fintype G] (h : Minimal 2 s) (hi : i ∉ J) :
    Fintype.card (generated s J) ^ 2 ≤ Fintype.card (generated s (insert i J)) := by
  let K := generated s J
  let H := generated s (insert i J)
  have incl : K ≤ H := generated_mono s (subset_insert _ _)
  have om : K ≤ omitGen s i := generated_le_omit s hi
  let f (z : K × K) : H :=
    ⟨z.1.val * s i * z.2.val,
     H.mul_mem (H.mul_mem (incl z.1.property) (mem_generated s (mem_insert_self _ _)))
       (incl z.2.property)⟩
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨u,v⟩ he
    have e : x.val * s i * y.val = u.val * s i * v.val := congrArg Subtype.val he
    have eq : s i * (y.val * v.val⁻¹) * (s i)⁻¹ = x.val⁻¹ * u.val := by
      calc
        _ = x.val⁻¹ * (x.val * s i * y.val) * v.val⁻¹ * (s i)⁻¹ := by group
        _ = _ := by rw [e]; group
    have ev := h.separation (om (K.mul_mem y.property (K.inv_mem v.property)))
      (by rw [eq]; exact om (K.mul_mem (K.inv_mem x.property) u.property))
    have ey : y = v := Subtype.ext (mul_inv_eq_one.mp ev)
    subst y
    exact Prod.ext (Subtype.ext (mul_right_cancel (mul_right_cancel e))) rfl
  simpa only [Fintype.card_prod, sq] using Fintype.card_le_of_injective f inj

theorem Minimal.double_exponential [Fintype G] (h : Minimal 2 s) (hj : J.Nonempty) :
    2 ^ (2 ^ (J.card - 1)) ≤ Fintype.card (generated s J) := by
  induction hj using Finset.Nonempty.cons_induction with
  | singleton i =>
    simp only [card_singleton, Nat.sub_self, pow_zero, pow_one]
    apply Fintype.one_lt_card_iff.mpr
    exact ⟨⟨s i,mem_generated s (mem_singleton_self _)⟩,1,
      fun he => h.nontrivial i (congrArg Subtype.val he)⟩
  | cons i J hi hJ ih =>
    rw [cons_eq_insert, card_insert_of_notMem hi, Nat.add_sub_cancel]
    have hc := card_pos.mpr hJ
    have he : 2 ^ J.card = (2 : ℕ) ^ (J.card - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    rw [he, pow_mul]
    exact (Nat.pow_le_pow_left ih _).trans (h.square_growth hi)

/-- Equivalent to log₂ log₂ |G| ≥ d−1, without rounding or real logs. -/
theorem Minimal.order_bound [Fintype I] [Nonempty I] [Fintype G] (h : Minimal 2 s) :
    2 ^ (2 ^ (Fintype.card I - 1)) ≤ Fintype.card G := by
  rw [← card_univ]
  exact (h.double_exponential univ_nonempty).trans
    (Fintype.card_le_of_injective _ (generated s univ).subtype_injective)

/-- A constructive witness to depth. Adjoining i to J replaces the previous
witness x by the commutator of x with its conjugate by sᵢ. -/
theorem Minimal.deep_element (h : Minimal 4 s) (hj : J.Nonempty) :
    ∃ x ∈ generated s J, x ∈ derivedSeries G (J.card-1) ∧ x ≠ 1 := by
  induction hj using Finset.Nonempty.cons_induction with
  | singleton i =>
    exact ⟨s i, mem_generated s (mem_singleton_self _), by simp, h.nontrivial _⟩
  | cons i J hi hJ ih =>
    obtain ⟨x,hx,hd,hn⟩ := ih
    rw [cons_eq_insert, card_insert_of_notMem hi, Nat.add_sub_cancel]
    let H := generated s (insert i J)
    have hx' : x ∈ H := generated_mono s (subset_insert i J) hx
    have hs : s i ∈ H := mem_generated s (mem_insert_self _ _)
    have hy := H.mul_mem (H.mul_mem hs hx') (H.inv_mem hs)
    refine ⟨⁅x,s i * x * (s i)⁻¹⁆, H.commutator_le_self
      (commutator_mem_commutator hx' hy), ?_, fun e => hn
        (h.conjugate (generated_le_omit s hi hx)
          (commutatorElement_eq_one_iff_commute.mp e))⟩
    have hstep := commutator_mem_commutator hd
      ((derivedSeries_normal G _).conj_mem _ hd (s i))
    rw [← derivedSeries_succ, Nat.sub_add_cancel (card_pos.mpr hJ)] at hstep
    exact hstep

theorem Minimal.derived_bound [Fintype I] (h : Minimal 4 s) {ℓ : ℕ}
    (hd : derivedSeries G ℓ = ⊥) : Fintype.card I ≤ ℓ := by
  by_contra! hlt
  have hj : (univ : Finset I).Nonempty :=
    card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨x,_,hx,hn⟩ := h.deep_element hj
  rw [card_univ] at hx
  have ht := derivedSeries_antitone G (show ℓ ≤ Fintype.card I - 1 by omega) hx
  rw [hd,mem_bot] at ht
  exact hn ht

end Cayley
