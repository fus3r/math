import Positioning.Draw.Blocks

/-! Mean-square sampling error for the full signed walk. Apply
convexity before averaging over the shared indices, leaving only
independent base letters in the variance calculation. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J L K R Z E : Type} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def order (A M J : Type) : Idx A M J ≃ ((Bool × M) × J) × A where
  toFun i := (((i.1.1.2,i.1.2),i.2),i.1.1.1)
  invFun x := (((x.2,x.1.1.1),x.1.1.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L] [Fintype K] [Fintype R] [Fintype Z]
    [Nonempty R] [Nonempty Z] [DecidableEq A] [DecidableEq M] [DecidableEq J] [DecidableEq L]

variable (F : Bool → K × R → E) (h : Z → M → K)

def mean := avg fun u => avg (F u)

def observed (P : Ω A M J L K R Z) := avg fun i : Idx A M J =>
  F i.1.1.2 (entry h i.1.2 i.2 P i.1.1.1)

variable [Nonempty A] [Nonempty M] [Nonempty J]

omit [Fintype L] [Fintype Z] [Nonempty R] [Nonempty Z] [DecidableEq A]
    [DecidableEq M] [DecidableEq J] [DecidableEq L] [Nonempty A] in
theorem difference (P : Ω A M J L K R Z) : observed F h P - mean F =
    avg (fun u : (Bool × M) × J => avg (fun a =>
      F u.1.1 (entry h u.1.2 u.2 P a)) - avg (F u.1.1)) := by
  rw [avg_sub]
  congr 1
  · rw [← avg_prod (fun x : ((Bool × M) × J) × A =>
      F x.1.1.1 (entry h x.1.1.2 x.1.2 P x.2))]
    exact avg_equiv (order A M J) _ _ (fun _ => rfl)
  · rw [avg_prod]
    simp only [avg_const]
    rw [avg_prod]
    simp only [avg_const,mean]

theorem residual (hf : ∀ u v, ‖F u v‖ ≤ 1) :
    (𝔼 P : Ω A M J L K R Z, ‖observed F h P - mean F‖^2) ≤ 1 / Fintype.card A := by
  simp only [difference]
  refine (expect_le_expect (fun _ _ => jensen _)).trans ?_
  rw [expect_comm]
  apply expect_bound
  intro u
  exact variance (F u.1.1) (hf _) (entry h u.1.2 u.2) (single h _ _) (pair h _ _)

end
end Multiplicity.Draw

