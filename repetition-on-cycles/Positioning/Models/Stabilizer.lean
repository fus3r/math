import Positioning.Models.Signed

/-! Good types and the deletion criteria for words seen between them. -/
namespace Multiplicity.Models
open Layers Subgroup Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E A F J I L : Type} [Group G] [Group K] {κ : K →* G} {U : Subgroup G}
  {a : I → G} {H : I → Subgroup G}

open scoped Pointwise

def move (G : Type) [Group G] : G →* Equiv.Perm (Subgroup G) :=
  (MulAction.toPermHom (MulAut G) (Subgroup G)).comp MulAut.conj

theorem move_def (x : G) (D : Subgroup G) :
    move G x D = D.map (MulAut.conj x : G →* G) := rfl

theorem move_eq {x : G} {D : Subgroup G} :
    move G x D = D ↔ x ∈ normalizer (D : Set G) :=
  mem_normalizer_iff_map_conj_eq.symm

def Good (κ : K →* G) (D : Subgroup G) := Fixed ((move G).comp κ) D

namespace Good
variable {D : Subgroup G} (h : Good κ D)
include h

theorem stable (k : K) : κ k ∈ normalizer (D : Set G) := move_eq.mp (h k)

theorem internal {x : G} (hx : x ∈ D) : rotations κ x ≤ D :=
  rotates_le h.stable hx

theorem normalizes {x : G} (hx : x ∈ normalizer (D : Set G)) :
    rotations κ x ≤ normalizer (D : Set G) :=
  rotates_le (fun k => Subgroup.le_normalizer (h.stable k)) hx

theorem shift (x : G) (k : K) : move G (x * κ k) D = move G x D := by
  rw [Layers.act,show move G (κ k) D = D from h k]

variable [Fintype K] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {π : Rep G E} {p d n r : ℕ} (S : Stage p d n r κ U π)
include S

theorem fixed {x : G} (hx : x ∈ U) (hy : Good κ (move G x D)) : move G x D = D :=
  rigid_move κ _ (S.rigid x hx) h hy

theorem span {x : G} (hx : x ∈ U) (hy : Good κ (move G x D)) :
    rotations κ x ≤ normalizer (D : Set G) :=
  h.normalizes (move_eq.mp (h.fixed S hx hy))

end Good

namespace Spans
variable {D : Subgroup G} (H₀ : Spans κ U a H) (h : Good κ D)
include H₀ h

theorem mem_iff (i : I) : a i ∈ D ↔ H i ≤ D :=
  ⟨fun hi => (H₀.whole i).trans (h.internal hi),fun hi => hi (H₀.mem i)⟩

theorem move_iff (i : I) :
    move G (a i) D = D ↔ H i ≤ normalizer (D : Set G) :=
  move_eq.trans ⟨fun hi => (H₀.whole i).trans (h.normalizes hi),fun hi => hi (H₀.mem i)⟩

theorem pair_iff {i j : I} (hne : i ≠ j) :
    (a i)⁻¹ * a j ∈ D ↔ H i ≤ D ∧ H j ≤ D := by
  refine ⟨fun hj => sup_le_iff.mp ((H₀.pair i j hne).trans (h.internal hj)),?_⟩
  exact fun hi => D.mul_mem (D.inv_mem (hi.1 (H₀.mem _))) (hi.2 (H₀.mem _))

theorem pair_move {i j : I} (hne : i ≠ j) :
    move G ((a i)⁻¹ * a j) D = D ↔ H i ≤ normalizer (D : Set G) ∧ H j ≤ normalizer (D : Set G) := by
  rw [move_eq]
  refine ⟨fun hj => sup_le_iff.mp ((H₀.pair i j hne).trans (h.normalizes hj)),?_⟩
  exact fun hi => Subgroup.mul_mem _ (Subgroup.inv_mem _ (hi.1 (H₀.mem _))) (hi.2 (H₀.mem _))

end Spans

end
end Multiplicity.Models

