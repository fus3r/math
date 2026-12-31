import Positioning.Words.Ordinary

/-!
The second projective possibility in the involution construction is an
immediate reversal. Thus the same cycle lemma applies to this action.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

variable {K : Type*} [Group K] (π : K →* Equiv.Perm D)

structure PairLine (b : K) (X : D → F) : Prop where
  nonzero : X ≠ 0
  square : b*b = 1
  flip : move (π b) X = -X
  stabilizer : ∀ g : K, ∀ c : F, move (π g) X = c • X → g = 1 ∨ g = b

theorem PairLine.edge {π : K →* Equiv.Perm D} {b : K} {X : D → F} (h : PairLine π b X)
    (g k : K) : Apart (move (π g) X) (move (π k) X) ∨ g = k ∨ k = g*b := by
  by_cases hn : Apart (move (π g) X) (move (π k) X)
  · exact .inl hn
  obtain ⟨c,hc⟩ := transport_line h.nonzero hn
  rcases h.stabilizer _ c hc with he | he
  · exact .inr (.inl (inv_mul_eq_one.mp he).symm)
  · right; right
    rw [inv_mul_eq_iff_eq_mul.mp he,mul_assoc,h.square,mul_one]

open Cayley
variable [DecidableEq I] (U : I → D → F) (B : I → K)

variable {π U B}

theorem order_two (hf : CharOK F m) {i : I} (h : PairLine π (B i) (U i)) :
    gens π m U B i * gens π m U B i = 1 := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left,gens,act_letter,h.flip,← letter_inv hf,
      mul_inv_cancel,SemidirectProduct.one_left]
  · exact h.square

theorem forward (hf : CharOK F m) (hu : ∀ i, PairLine π (B i) (U i)) (a : Letter I) :
    value (gens π m U B) a = gens π m U B a.1 := by
  unfold value
  split
  · rfl
  · exact inv_eq_of_mul_eq_one_right (order_two hf (hu _))

def reflected (hf : CharOK F m) (hu : ∀ i, PairLine π (B i) (U i)) :
    Trail m D F (gens π m U B) where
  view := SemidirectProduct.left
  ink := fun g a => move (π g.right) (U a.1)
  mark := fun _ a => move_ne _ (hu a.1).nonzero
  next := by
    intro g a
    rw [forward hf hu]
    simp only [SemidirectProduct.mul_left,gens,act_letter]
  edge := by
    intro i b c g k hp
    rw [forward hf hu] at hp
    rcases (hu i).edge g.right k.right with he | he | he
    · exact .inl he
    · exact .inr (.inl (by rw [he]))
    · right; right
      rw [forward hf hu,forward hf hu]
      exact ⟨SemidirectProduct.ext hp.symm he,order_two hf (hu i)⟩

theorem minimal_involutions {M : ℕ} (hM : 0 < M) (hf : CharOK F (2*M))
    (hu : ∀ i, PairLine π (B i) (U i)) :
    Minimal M (gens π (2*M) U B) ∧ ∀ i, gens π (2*M) U B i * gens π (2*M) U B i = 1 :=
  ⟨(reflected hf hu).minimal hf (by omega) le_rfl,fun i => order_two hf (hu i)⟩

end
end Multiplicity.Words

