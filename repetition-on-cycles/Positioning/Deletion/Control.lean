import Positioning.Deletion.Partial

/-! No change of the projections is needed. The squared norms of
the two children sum to the squared norm of the parent at every split. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]
variable (π : Rep V E) (D : I → Subgroup V) (ρ : Rep G E) (s : I → G)
    {η : ℝ} (he : 0 ≤ η) (h : ∀ i, Commutes π (D i) ρ) (hc : ∀ i j, Near π (D i) (D j) η)

variable [FiniteDimensional ℝ E] {r ε : ℝ} (hr : Small G r) (hm : Mixing s ε) (hε : 0 ≤ ε)

def error (ε r η : ℝ) (n : ℕ) := Real.sqrt (ε+r) + n * (4*η)

include he h hc hr hm hε

theorem partial_bound (a : Finset I) (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : E) :
    |partialSum π D ρ s a w x| ≤ error ε r η a.card * ‖x‖^2 := by
  induction a using Finset.induction_on generalizing w x with
  | empty =>
    simp only [partialSum,notMem_empty,ite_false,fluctuation_bot,error,card_empty,
      Nat.cast_zero,zero_mul,add_zero]
    exact representation ρ x hr hm hε w hw
  | @insert j a hj ih =>
    let y := project π (D j) x
    have hu := partial_split π D ρ s he h hc hj w hw x
    refine (abs_sub_le _ (partialSum π D ρ s a w y + partialSum π D ρ s a (drop j w) (x-y))
      0 |>.trans' (le_of_eq (by rw [sub_zero]))).trans ?_
    rw [sub_zero]
    refine (add_le_add hu ((abs_add_le _ _).trans
      (add_le_add (ih w hw y) (ih _ (dropped j hw) (x-y))))).trans_eq ?_
    rw [← mul_add,pythagoras,card_insert_of_notMem hj]
    unfold error
    rw [Nat.cast_add,Nat.cast_one]
    ring

theorem control (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : E) :
    |𝔼 i, w i * fluctuation π (D i) ρ x (s i)| ≤ error ε r η (Fintype.card I) * ‖x‖^2 := by
  simpa only [partialSum,mem_univ,ite_true,card_univ] using
    partial_bound π D ρ s he h hc hr hm hε univ w hw x

end
end Multiplicity.Deletion

