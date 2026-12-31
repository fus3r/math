import Positioning.Words.Projective
import Positioning.Words.Minimal

/-!
The semidirect product construction in multiplicity.tex §2. The core
coordinate at the forward tail determines the projective class. For
a reversed edge the forward tail is its endpoint.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

variable {K : Type*} [Group K] (π : K →* Equiv.Perm D)

open Cayley
variable [DecidableEq I] (U : I → D → F) (B : I → K)

def signed (g : Ambient π m I F) (a : Letter I) : D → F :=
  if a.2 then move (π g.right) (U a.1)
  else -move (π (g.right * (B a.1)⁻¹)) (U a.1)

theorem signed_step (hf : CharOK F m) (g : Ambient π m I F) (a : Letter I) :
    (g * value (gens π m U B) a).left = g.left * letter m a.1 (signed π U B g a) := by
  obtain ⟨i,b⟩ := a
  cases b
  · simp only [signed,value,gens,Bool.false_eq_true,ite_false,SemidirectProduct.mul_left,
      SemidirectProduct.inv_left,letter_inv hf,act_letter,move_neg,map_mul,move_mul]
  · simp only [signed,value,gens,ite_true,SemidirectProduct.mul_left,act_letter]

def ordinary (hf : CharOK F m) (hu : ∀ i, FreeLine π (U i)) :
    Trail m D F (gens π m U B) where
  view := SemidirectProduct.left
  ink := signed π U B
  mark := by
    intro g a
    unfold signed
    split
    · exact move_ne _ (hu _).1
    · exact neg_ne_zero.mpr (move_ne _ (hu _).1)
  next := signed_step π U B hf
  edge := by
    intro i b c g k hp
    cases b <;> cases c
    · by_cases h : g.right * (B i)⁻¹ = k.right * (B i)⁻¹
      · exact .inr (.inl (by simp only [signed,Bool.false_eq_true,ite_false,h]))
      exact .inl ((hu i).apart h).neg_left.neg_right
    · by_cases h : g.right * (B i)⁻¹ = k.right
      · exact .inr (.inr ⟨SemidirectProduct.ext hp.symm h.symm,inv_mul_cancel _⟩)
      exact .inl ((hu i).apart h).neg_left
    · by_cases h : g.right = k.right * (B i)⁻¹
      · have hk : k.right = g.right * B i := by rw [h,inv_mul_cancel_right]
        exact .inr (.inr ⟨SemidirectProduct.ext hp.symm hk,mul_inv_cancel _⟩)
      exact .inl ((hu i).apart h).neg_right
    · by_cases h : g.right = k.right
      · exact .inr (.inl (by simp only [signed,ite_true,h]))
      exact .inl ((hu i).apart h)

theorem minimal {M : ℕ} (hM : 0 < M) (hf : CharOK F (2*M))
    (hu : ∀ i, FreeLine π (U i)) : Minimal M (gens π (2*M) U B) :=
  (ordinary π U B hf hu).minimal hf (by omega) le_rfl

end
end Multiplicity.Words

