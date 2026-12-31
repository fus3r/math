import Positioning.Deletion.Parameters

/-! Any two private subgroups in the same bounded collection of
letters have almost commuting invariant projections. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]

open Words Words.Construction
variable [FiniteDimensional ℝ E] {p m L M n : ℕ} [Fact p.Prime]

theorem near {N T : Type} [DecidableEq T] {a : Finset T}
    [Fintype (Space m T N p)] (π : Rep (Space m T N p) E)
    (hp : L < p) (hL : (m+1)^a.card ≤ L) {A B : Subgroup (Space m T N p)}
    (ha : A ≤ letters m a N p) (hb : B ≤ letters m a N p) :
    Near π A B (eta L p) := by
  intro x
  have ht : ‖project π B (project π A x) - project π (B ⊔ A) x‖ ≤
      LocalMix.loss p 0 L * ‖x‖ := projection_product π hp hL hb ha x
  rw [sup_comm] at ht
  have hu : ‖project π A (project π B x) - project π (A ⊔ B) x‖ ≤
      LocalMix.loss p 0 L * ‖x‖ := projection_product π hp hL ha hb x
  have hh := norm_sub_le_of_le ht hu
  rw [sub_sub_sub_cancel_right] at hh
  exact hh.trans_eq (by rw [eta,mul_assoc,two_mul])

theorem private_le {a : Finset (Label n p)} {i : Label n p} (hi : i ∈ a) :
    H M n p i ≤ letters (2*M) a (Fin n) p := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨v,_,rfl⟩
  exact atom_mem hi v

theorem private_near (π : Rep (Private M n p) E) (hp : (2*M+1)^2 < p)
    (i j : Label n p) : Near π (H M n p i) (H M n p j) (eta ((2*M+1)^2) p) := by
  refine near (a := {i,j}) π hp (Nat.pow_le_pow_right (by omega) card_le_two)
    (private_le ?_) (private_le ?_)
  · simp
  simp

end
end Multiplicity.Deletion

