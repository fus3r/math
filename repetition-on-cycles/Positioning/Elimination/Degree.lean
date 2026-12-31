import Positioning.Elimination.Chart
import Positioning.Differences.Vector

/-! Explicit bounds on the degree of the covering map. -/
namespace Multiplicity.Elimination
open Matrix
open scoped Classical
noncomputable section

variable {N F : Type*} [DecidableEq N] [Fintype N] [Field F]
open Differences

variable {W : Type*} [AddCommMonoid W]

theorem pulse_degree (b : N × N) {t : W → F} (h : Degree 1 t) :
    Entries 1 (fun w => (pulse b (t w)).val) := by
  by_cases hb : b.1 ≠ b.2
  · intro i j
    simp only [pulse,dite_eq_left hb,row,SpecialLinearGroup.transvection_coe,
      Matrix.add_apply,Matrix.single_apply]
    apply Degree.add (constant _ _)
    split
    · exact h
    · exact constant _ _
  · simp only [pulse,dite_eq_right hb]
    exact entries_const _ _

theorem sweepList_degree (l : List (N × N)) {a : W → N × N → F}
    (h : ∀ b, Degree 1 (fun w => a w b)) :
    Entries l.length (fun w => (sweepList l (a w)).val) := by
  induction l with
  | nil => exact entries_const _ _
  | cons b l ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (pulse_degree b (h b)).mul ih

theorem sweep_degree {a : W → N × N → F} (h : ∀ b, Degree 1 (fun w => a w b)) :
    Entries (Fintype.card N * Fintype.card N) (fun w => (sweep (a w)).val) := by
  simpa only [sweep,Finset.length_toList,Finset.card_univ,Fintype.card_prod] using
    sweepList_degree Finset.univ.toList h

theorem cover_degree (r : ℕ) {a : W → Inputs N F r}
    (h : ∀ i b, Degree 1 (fun w => a w i b)) :
    Entries ((Fintype.card N * Fintype.card N)*r) (fun w => (cover r (a w)).val) := by
  induction r with
  | zero => exact entries_const _ _
  | succ r ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (sweep_degree (a := fun w => a w 0) (h 0)).mul
      (ih (a := fun w => Fin.tail (a w)) (fun i => h i.succ))

def degree (n : ℕ) := n*n*count n

theorem chart_degree :
    Entries (degree (Fintype.card N)) (fun w : Domain N F => (chart w).val) :=
  cover_degree _ (a := id) (fun _ _ => linear _ (fun _ _ => rfl))

theorem chart_right (g : SL N F) :
    Entries (degree (Fintype.card N)) (fun w => (chart w * g).val) :=
  chart_degree.mul (entries_const 0 g.val)

end
end Multiplicity.Elimination
