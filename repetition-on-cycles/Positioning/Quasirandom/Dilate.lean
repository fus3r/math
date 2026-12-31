import Positioning.Elimination.Bound
import Positioning.Expansion.Fourier

/-! A diagonal torus rescales any elementary row subgroup
by every nonzero scalar as soon as the rank reaches three. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module ZMod
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {N F : Type} [Fintype N] [DecidableEq N] [Field F] {i j : N}

def root (hij : i ≠ j) : Abelian F (SL N F) where
  map := row hij
  zero := by
    apply Subtype.ext
    change transvection i j (0:F) = 1
    simp [transvection]
  add := SpecialLinearGroup.transvection_add hij

theorem dilate (hn : 3 ≤ Fintype.card N) (hij : i ≠ j) (t : Fˣ) :
    ∃ d : SL N F, ∀ v : F, row hij v * d = d * row hij (t.val*v) := by
  obtain ⟨k,hk⟩ : ∃ k : N, k ∉ ({i,j} : Finset N) := by
    by_contra! h
    have hu := card_le_card (show univ ⊆ ({i,j} : Finset N) from fun a _ => h a)
    rw [card_univ] at hu
    exact (show ¬ Fintype.card N ≤ 2 by omega) (hu.trans card_le_two)
  simp only [mem_insert,mem_singleton,not_or] at hk
  let d : N → F := fun l => (if l = j then t.val else 1) * (if l = k then (t⁻¹).val else 1)
  have he : (diagonal d).det = 1 := by
    rw [det_diagonal]
    simp only [d,prod_mul_distrib,prod_ite_eq',mem_univ,ite_true,Units.mul_inv]
  refine ⟨⟨diagonal d,he⟩,fun v => ?_⟩
  apply Subtype.ext
  change transvection i j v * diagonal d = diagonal d * transvection i j (t.val*v)
  rw [transvection,transvection,add_mul,mul_add,one_mul,mul_one]
  congr 1
  ext a b
  rw [mul_diagonal,diagonal_mul,single_apply,single_apply]
  split
  · next h =>
      rcases h with ⟨rfl,rfl⟩
      simp [d,hij,Ne.symm hk.1,Ne.symm hk.2,mul_comm]
  · simp

end
end Multiplicity.Quasirandom

