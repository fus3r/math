import Positioning.Weighted.Blocks
import Positioning.Transfer.Uniform

/-! The weighted comparison of §11 for the original construction,
uniform over all weights in the closed interval [0,1]. -/
namespace Multiplicity.Weighted
open Words Finset MultiplicityAudit
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words.Construction AlphabetCut
variable {M n p : ℕ} [Fact p.Prime]

theorem deletes_on {I : Type} (r : I → Label n p) (hr : Function.Injective r) :
    Deletes (fun i => H M n p (r i)) := by
  intro P
  let Q : Label n p → Prop := fun j => ∃ i, r i = j ∧ P i
  refine ⟨erase Q (2*M) _ _,?_⟩
  intro i x hx
  have he : Q (r i) ↔ P i := by
    refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
    rintro ⟨j,hj,h⟩
    exact hr hj ▸ h
  simp only [private_erase Q (r i) x hx,he]

theorem comparison (M : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℕ, ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      Every (step M n p) (priv M n p) δ := by
  obtain ⟨r,hr⟩ := Transfer.comparison M δ hd
  refine ⟨r,fun n hn h6 => ?_⟩
  obtain ⟨P,hP⟩ := hr n hn h6
  refine ⟨P,fun p hp _ => ?_⟩
  exact every (step M n p) (priv M n p) (hP p hp)
    (fun i g => stable _ _ _ _ g _ (left_mem M n p i.val))
    (deletes_on (fun i : Kept n p => i.val) Subtype.val_injective)

end
end Multiplicity.Weighted

