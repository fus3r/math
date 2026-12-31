import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
A uniform transvection chart for the core, over the given field.
We track a bound on the number of row additions so that the chart
degree is independent of the prime.
-/
namespace Multiplicity.Elimination
open Matrix
open scoped Classical
noncomputable section

variable {N F : Type*} [DecidableEq N] [Fintype N] [Field F]

abbrev SL (N F : Type*) [DecidableEq N] [Fintype N] [Field F] :=
  Matrix.SpecialLinearGroup N F

abbrev row {i j : N} (h : i ≠ j) (c : F) : SL N F :=
  SpecialLinearGroup.transvection h c

def Basic (A : SL N F) := ∃ i j : N, ∃ h : i ≠ j, ∃ c : F, A = row h c

def Reach (k : ℕ) (A B : SL N F) :=
  ∃ l : List (SL N F), l.length ≤ k ∧ (∀ t ∈ l, Basic t) ∧ A = l.prod * B

variable {A B C : SL N F} {i j : N} {k d : ℕ}

theorem Reach.refl (A : SL N F) (k : ℕ) : Reach k A A :=
  ⟨[],by simp,by simp,by simp⟩

theorem Reach.row (A : SL N F) (h : i ≠ j) (c : F) : Reach 1 A (Elimination.row h c * A) := by
  refine ⟨[(Elimination.row h c)⁻¹],le_rfl,?_,by simp⟩
  intro t ht
  rw [List.mem_singleton.mp ht]
  exact ⟨i,j,h,-c,SpecialLinearGroup.transvection_inv h c⟩

theorem Reach.mono (h : Reach k A B) (hd : k ≤ d) : Reach d A B := by
  obtain ⟨l,hl,hh,he⟩ := h
  exact ⟨l,hl.trans hd,hh,he⟩

theorem Reach.trans (h : Reach k A B) (h' : Reach d B C) : Reach (k+d) A C := by
  obtain ⟨l,hl,hh,rfl⟩ := h
  obtain ⟨r,hr,hg,rfl⟩ := h'
  exact ⟨l++r,by rw [List.length_append]; exact Nat.add_le_add hl hr,
    fun _ ht => (List.mem_append.mp ht).elim (hh _) (hg _),
    by rw [List.prod_append,mul_assoc]⟩

def Done (s : Finset N) (A : SL N F) := ∀ j ∉ s, ∀ i, A.val i j = (1 : Matrix N N F) i j

variable {s : Finset N}

theorem row_same (h : i ≠ j) (c : F) (A : SL N F) (a : N) :
    (row h c * A).val i a = A.val i a + c * A.val j a :=
  transvection_mul_apply_same _ _ _ _ _

theorem row_other (h : i ≠ j) (c : F) (A : SL N F) (a b : N) (ha : a ≠ i) :
    (row h c * A).val a b = A.val a b :=
  transvection_mul_apply_of_ne _ _ _ _ ha _ _

theorem Done.row (h : Done s A) (hj : j ∈ s) (hij : i ≠ j) (c : F) :
    Done s (Elimination.row hij c * A) := by
  intro a ha b
  by_cases hb : b = i
  · have hn : j ≠ a := by rintro rfl; contradiction
    rw [hb,row_same,h a ha,h a ha,Matrix.one_apply_ne hn,mul_zero,add_zero]
  · rw [row_other _ _ _ _ _ hb,h a ha]

theorem Done.inv (h : Done s A) : Done s A⁻¹ := by
  intro a ha b
  have he : (A⁻¹).val * A.val = (1 : Matrix N N F) := by
    change (A⁻¹*A).val = _
    rw [inv_mul_cancel]; rfl
  have ht := congrArg (fun M => M b a) he
  simp only [Matrix.mul_apply,h a ha] at ht
  simpa [Matrix.one_apply] using ht

theorem Done.pivot (h : Done s A) (hj : j ∈ s) : ∃ t ∈ s, A.val t j ≠ 0 := by
  have he : (A⁻¹).val * A.val = (1 : Matrix N N F) := by
    change (A⁻¹*A).val = _
    rw [inv_mul_cancel]; rfl
  have ht := congrArg (fun M => M j j) he
  simp only [Matrix.mul_apply,Matrix.one_apply_eq] at ht
  obtain ⟨t,_,hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  refine ⟨t,?_,right_ne_zero_of_mul hv⟩
  by_contra hn
  have hne : j ≠ t := fun hh => hn (hh ▸ hj)
  exact left_ne_zero_of_mul hv ((h.inv t hn _).trans (Matrix.one_apply_ne hne))

end
end Multiplicity.Elimination
