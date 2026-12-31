import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Positioning.Words.Triple

/-! Coordinate embeddings and determinant-one extensions by the
identity on the unused coordinates. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {N M K F : Type*} [CommRing F] [Fintype M] [DecidableEq M]
  [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]

def inc (F : Type*) [CommRing F] (e : N → M) : Matrix M N F :=
  (1 : Mat M F).submatrix id e

omit [Fintype M] [Fintype N] [DecidableEq N] in
theorem inc_apply (e : N → M) (i : M) (j : N) :
    inc F e i j = if i = e j then 1 else 0 := Matrix.one_apply

omit [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] in
theorem mul_inc (A : Matrix K M F) (e : N → M) : A * inc F e = A.submatrix id e :=
  Matrix.mul_submatrix_one (Equiv.refl _) e A

omit [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] in
theorem inc_mul (e : N → M) (A : Matrix M K F) : (inc F e)ᵀ * A = A.submatrix e id := by
  rw [inc,transpose_submatrix,transpose_one]
  exact Matrix.one_submatrix_mul e (Equiv.refl _) A

omit [Fintype N] [DecidableEq N] [Fintype K] in
theorem inc_comp (e : M → K) (f : N → M) : inc F e * inc F f = inc F (e ∘ f) := by
  rw [mul_inc]
  rfl

omit [Fintype N] in
theorem inc_self {e : N → M} (h : Function.Injective e) : (inc F e)ᵀ * inc F e = 1 := by
  rw [inc_mul]
  exact Matrix.submatrix_one e h

omit [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K] in
theorem inc_disjoint {e : N → M} {f : K → M} (h : ∀ i j, e i ≠ f j) :
    (inc F e)ᵀ * inc F f = 0 := by
  ext i j
  simp only [inc_mul,submatrix_apply,inc_apply,id_eq,h,ite_false,Matrix.zero_apply]

def enlarge (e : N → M) (A : Mat N F) : Mat M F :=
  1 + inc F e * ((A-1) * (inc F e)ᵀ)

theorem enlarge_det {e : N → M} (h : Function.Injective e) (A : Mat N F) :
    (enlarge e A).det = A.det := by
  rw [enlarge,det_one_add_mul_comm,Matrix.mul_assoc,inc_self h,Matrix.mul_one,
    add_sub_cancel]

theorem enlarge_act {e : N → M} (h : Function.Injective e) (A : Mat N F) :
    enlarge e A * inc F e = inc F e * A := by
  rw [enlarge,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,inc_self h,Matrix.mul_one,
    Matrix.mul_sub,Matrix.mul_one,add_sub_cancel]

omit [Fintype K] [DecidableEq K] in
theorem enlarge_other {e : N → M} {f : K → M} (h : ∀ i j, e i ≠ f j) (A : Mat N F) :
    enlarge e A * inc F f = inc F f := by
  rw [enlarge,Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,inc_disjoint h,
    Matrix.mul_zero,Matrix.mul_zero,add_zero]

def padded {e : N → M} (h : Function.Injective e) (A : SpecialLinearGroup N F) :
    SpecialLinearGroup M F := ⟨enlarge e A.val,(enlarge_det h _).trans A.property⟩

end
end Multiplicity.Frames

