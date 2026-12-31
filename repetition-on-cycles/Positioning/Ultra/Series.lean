import Positioning.Ultra.Bundle

/-! The length of the local central series is uniform, so each layer
passes directly to the reduced product. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}

theorem internal_stable {D : ∀ i, Subgroup (G i)} {a : ∀ i, G i}
    (h : ∀ i, Preserves (D i) (a i)) : Preserves (internal D) (push a) := by
  intro b
  obtain ⟨b,rfl⟩ := push_surj b
  rw [push_transport,internal_mem,internal_mem]
  exact ⟨fun hb => hb.mono fun i hi => (h i _).mp hi,fun hb => hb.mono fun i hi => (h i _).mpr hi⟩

theorem internal_bot (G : ℕ → Type) [∀ i, Group (G i)] :
    internal (fun i => (⊥ : Subgroup (G i))) = ⊥ := by
  rw [eq_bot_iff]
  intro a
  obtain ⟨b,rfl⟩ := push_surj a
  rw [internal_mem,Subgroup.mem_bot,push_one]
  exact fun h => h.mono fun _ hi => Subgroup.mem_bot.mp hi

namespace Bundle
variable (W : Bundle G B J L)

def series {m : ℕ} (H : ∀ i, Series (W.walk i) (W.old i) m) : Series W.joint W.tests m where
  layer l n := internal fun i => (H i).layer l n
  stable l n b j := internal_stable fun i => (H i).stable l n b j
  start l := internal_mem.mpr (.of_forall fun i => (H i).start l)
  duplicates l b j k := by
    rw [W.step,W.step,push_inv,push_mul,internal_mem]
    exact .of_forall fun i => (H i).duplicates l b j k
  central l n a ha b hb := by
    obtain ⟨a,rfl⟩ := push_surj a
    obtain ⟨b,rfl⟩ := push_surj b
    rw [internal_mem] at ha hb
    simp only [push_inv,push_mul,internal_mem]
    exact (ha.and hb).mono fun i hi => (H i).central l n _ hi.1 _ hi.2
  ends l n hn := by
    simp only [fun i => (H i).ends l n hn,internal_bot]

end Bundle

end
end Multiplicity.Ultra

