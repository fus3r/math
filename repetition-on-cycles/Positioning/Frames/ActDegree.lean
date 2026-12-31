import Positioning.Frames.Pattern
import Positioning.Differences.Determinant

/-! A bound on the degrees of the entries of any fixed mixed word,
uniform in the prime field. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

open Differences
variable {A B I J C N F W : Type} [Field F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [AddCommMonoid W] {d : ℕ}

theorem inverse_degree {P : W → SpecialLinearGroup N F} (h : Entries d (fun w => (P w).val)) :
    Entries (d*Fintype.card N) (fun w => ((P w)⁻¹).val) := by
  intro i j
  simp only [SpecialLinearGroup.coe_inv,adjugate_apply]
  apply Entries.det
  intro a b
  simp only [updateRow_apply]
  split
  · exact constant _ _
  · exact h a b

theorem block_degree {X : W → Bool → Mat N F} (h : ∀ a, Entries d (fun w => X w a))
    (s : Step B) : Entries d (fun w => (block (X w) s).val) := by
  have he : Entries d (fun w => coeff (X w) s.2.2) := by
    cases s.2.2 with
    | none => exact entries_const d 1
    | some a => exact h _
  unfold block
  split
  · have hh := ((entries_const 0 (col F N s.1)).mul he).mul (entries_const 0 (col F N s.2.1)ᵀ)
    rw [zero_add,Nat.add_zero] at hh
    exact fun i j => (constant d ((1 : Mat (B × N) F) i j)).add (hh i j)
  · exact entries_const d 1

structure Polynomial (d : ℕ) (P : W → Base A B N F) : Prop where
  free : ∀ a, Entries d (fun w => ((P w).1 a).val)
  ring : ∀ a, Entries d (fun w => (P w).2 a)

def Bounded (N : Type) [Fintype N] [DecidableEq N] (g : Op A B) (d k : ℕ) : Prop :=
  ∀ {F W : Type} [Field F] [AddCommMonoid W] {P : W → Base A B N F},
    Polynomial d P → Entries k (fun w => (act (P w) g).val)

theorem word_degree (N : Type) [Fintype N] [DecidableEq N] (g : Op A B) (d : ℕ) :
    ∃ k, Bounded N g d k := by
  induction g using FreeGroup.induction_on with
  | one =>
    refine ⟨0,?_⟩
    intro F W _ _ P _
    simp only [map_one]
    exact entries_const _ _
  | of s =>
    refine ⟨d,?_⟩
    intro F W _ _ P hP
    cases s with
    | inl a =>
      simp only [act,FreeGroup.lift_apply_of,Sum.elim_inl]
      exact hP.free _
    | inr s =>
      simp only [act,FreeGroup.lift_apply_of,Sum.elim_inr]
      exact block_degree hP.ring _
  | inv_of s ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*Fintype.card (B × N),?_⟩
    intro F W _ _ P hP
    simp only [map_inv]
    exact inverse_degree (hk hP)
  | mul x y hx hy =>
    obtain ⟨k,hk⟩ := hx
    obtain ⟨l,hl⟩ := hy
    refine ⟨k+l,?_⟩
    intro F W _ _ P hP
    simp only [map_mul,SpecialLinearGroup.coe_mul]
    exact (hk hP).mul (hl hP)

theorem pattern_degree [Fintype J] (N : Type) [Fintype N] [DecidableEq N]
    (D : Pattern A B I J) (d : ℕ) : ∃ k, ∀ j, Bounded N (D.op j) d k := by
  choose k hk using fun j => word_degree N (D.op j) d
  refine ⟨univ.sup k,?_⟩
  intro j F W _ _ P hP
  exact (hk _ hP).mono (le_sup (mem_univ j))

end
end Multiplicity.Frames

