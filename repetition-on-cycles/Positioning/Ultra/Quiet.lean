import Positioning.Ultra.Fibres

/-! Quietness in the reduced product implies quietness on the entire
finite private subgroup on a set belonging to the ultrafilter. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}
namespace Fibres
variable {W : Bundle G B J L} (V : Fibres W)

theorem on_generators {j : B × J} {a : ∀ i, G i}
    (h : Quiet V.limitCore.H (push a) j) :
    ∀ᶠ i in along, ∀ b ∈ V.gens i j, transport b (a i) = a i := by
  by_contra hn
  have he : ∀ᶠ i in along, ∃ b ∈ V.gens i j, transport b (a i) ≠ a i := by
    simpa only [not_forall,exists_prop] using Ultra.neg.mp hn
  have hh (i : ℕ) : ∃ b ∈ V.gens i j, (∃ c ∈ V.gens i j, transport c (a i) ≠ a i) →
      transport b (a i) ≠ a i := by
    by_cases hi : ∃ c ∈ V.gens i j, transport c (a i) ≠ a i
    · exact ⟨_,hi.choose_spec.1,fun _ => hi.choose_spec.2⟩
    exact ⟨1,V.one i j,fun e => (hi e).elim⟩
  choose b hb hb' using hh
  have hu := h (push b) (Subgroup.subset_closure (V.mem.mpr (.of_forall hb)))
  rw [push_transport,push_eq] at hu
  obtain ⟨i,hi,hi'⟩ := (he.and hu).exists
  exact hb' i hi hi'

theorem quiet {j : B × J} {a : ∀ i, G i}
    (h : Quiet V.limitCore.H (push a) j) :
    ∀ᶠ i in along, Quiet (V.core i).H (a i) j := by
  filter_upwards [V.on_generators h] with i hi
  intro b hb
  rw [V.closure] at hb
  induction hb using Subgroup.closure_induction with
  | mem _ h => exact hi _ h
  | one => exact transport_one _
  | mul _ _ _ _ h₁ h₂ => rw [transport_mul,h₁,h₂]
  | inv _ _ h₁ => rw [← h₁,← transport_mul,mul_inv_cancel,transport_one,h₁]

end Fibres

variable [Fintype L] {Y : ∀ i, L → G i}
def pushed (Y : ∀ i, L → G i) : L → Product G := fun l => push fun i => Y i l

theorem mask {c : L → ℝ} (h : Mask (pushed Y) c) : ∀ᶠ i in along, Mask (Y i) c := by
  have hh : ∀ᶠ i in along, ∀ l, Y i l = 1 → c l = 0 := by
    refine eventually_all.mpr fun l => ?_
    by_cases he : c l = 0
    · exact .of_forall fun _ _ => he
    exact (Ultra.neg.mp (mt (fun h' => h.2 l (push_one.mpr h')) he)).mono fun _ hn e => (hn e).elim
  exact hh.mono fun _ hi => ⟨h.1,hi⟩

theorem distinct (h : Distinct (pushed Y)) : ∀ᶠ i in along, Distinct (Y i) := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases hj : pushed Y j = 1
  · exact (push_one.mp hj).mono fun _ hi _ h' => (h' hi).elim
  by_cases hk : pushed Y k = 1
  · exact (push_one.mp hk).mono fun _ hi _ _ h' => (h' hi).elim
  by_cases he : j = k
  · exact .of_forall fun _ hn => (hn he).elim
  exact (push_ne.mp (h j k he hj hk)).mono fun _ hi _ _ _ => hi

namespace Fibres
variable {W : Bundle G B J L} (V : Fibres W)

theorem silent {s : Finset (B × J)} {c : L → ℝ} {a : ∀ i, G i}
    (h : ∀ l, c l ≠ 0 → ∀ j ∈ s, Quiet V.limitCore.H (transport (push a) (pushed Y l)) j) :
    ∀ᶠ i in along, ∀ l, c l ≠ 0 → ∀ j ∈ s, Quiet (V.core i).H (transport (a i) (Y i l)) j := by
  refine eventually_all.mpr fun l => ?_
  by_cases he : c l = 0
  · exact .of_forall fun _ hn => (hn he).elim
  have hh := h l he
  simp only [pushed,push_transport] at hh
  exact ((eventually_all_finset _).mpr (fun j hj => V.quiet (hh j hj))).mono fun _ hi _ => hi

end Fibres

end
end Multiplicity.Ultra

