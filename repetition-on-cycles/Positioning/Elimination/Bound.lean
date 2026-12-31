import Positioning.Elimination.Column
import Positioning.Layers.Prime

/-!
Bounded elimination and the generation hypothesis of the layer estimate.
-/
namespace Multiplicity.Elimination
open Matrix
open scoped Classical
noncomputable section

variable {N F : Type*} [DecidableEq N] [Fintype N] [Field F]

variable {A : SL N F} {s : Finset N} {j : N}

theorem Done.reduce (h : Done s A) (hj : j ∈ s) :
    ∃ B, Reach (2+Fintype.card N) A B ∧ Done (s.erase j) B := by
  obtain ⟨C,hC,hc,he⟩ := h.normalize hj
  obtain ⟨B,hB,hb,hj',ht⟩ := hc.clear hj he Finset.univ
  rw [Finset.card_univ] at hB
  refine ⟨B,hC.trans hB,?_⟩
  intro k hk i
  by_cases hkj : k = j
  · subst k
    by_cases hij : i = j
    · rw [hij,hj',Matrix.one_apply_eq]
    · rw [ht i (Finset.mem_univ _) hij,Matrix.one_apply_ne hij]
  · exact hb _ (fun h => hk (Finset.mem_erase.mpr ⟨hkj,h⟩)) _

theorem Done.eliminate (h : Done s A) :
    Reach ((2+Fintype.card N)*s.card) A 1 := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have he : A = 1 := SpecialLinearGroup.ext _ _ fun i j => h j (by simp) i
    rw [he]; exact Reach.refl _ _
  | @insert j s hj ih =>
    obtain ⟨B,hB,hb⟩ := h.reduce (Finset.mem_insert_self _ _)
    rw [Finset.erase_insert hj] at hb
    rw [Finset.card_insert_of_notMem hj,Nat.mul_succ,Nat.add_comm]
    exact hB.trans (ih hb)

def count (n : ℕ) := (2+n)*n

theorem factor (A : SL N F) :
    ∃ l : List (SL N F), l.length ≤ count (Fintype.card N) ∧ (∀ t ∈ l, Basic t) ∧ A = l.prod := by
  have hh : Done Finset.univ A := fun _ h => (h (Finset.mem_univ _)).elim
  obtain ⟨l,hl,he,h⟩ := hh.eliminate
  rw [Finset.card_univ] at hl
  rw [mul_one] at h
  exact ⟨l,hl,he,h⟩

theorem Basic.exponent {p : ℕ} [CharP F p] (h : Basic A) : A^p = 1 := by
  obtain ⟨i,j,hij,c,rfl⟩ := h
  have he (k : ℕ) : row hij c ^ k = row hij ((k:F)*c) := by
    induction k with
    | zero => simp [row,SpecialLinearGroup.transvection_coeff_zero]
    | succ k ih =>
      rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul]
      exact (SpecialLinearGroup.transvection_add hij _ _).symm
  rw [he,CharP.cast_eq_zero F p,zero_mul]
  exact SpecialLinearGroup.transvection_coeff_zero _

theorem generated (N F : Type*) [DecidableEq N] [Fintype N] [Field F]
    (p : ℕ) [CharP F p] : Layers.ByPrime (SL N F) p := by
  apply top_unique
  intro A _
  obtain ⟨l,_,hl,rfl⟩ := factor A
  exact Subgroup.list_prod_mem _ (fun t ht => Subgroup.subset_closure ((hl t ht).exponent (p := p)))

end
end Multiplicity.Elimination
