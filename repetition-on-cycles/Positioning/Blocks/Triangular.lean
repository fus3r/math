import Positioning.Blocks.Swap
import Mathlib.LinearAlgebra.Matrix.Block

/-! Unitriangular matrices, with a choice of ordering for the rows. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {α : Type} [LinearOrder α] {b : N → α} {x y : Mat N F}

def Uni (b : N → α) (x : Mat N F) := x.BlockTriangular b ∧ ∀ i, x i i = 1

omit [Fintype N] in
theorem Uni.one (b : N → α) : Uni b (1 : Mat N F) :=
  ⟨blockTriangular_one,fun _ => Matrix.one_apply_eq _⟩

omit [DecidableEq N] in
theorem Uni.mul (hx : Uni b x) (hy : Uni b y) (hb : Function.Injective b) :
    Uni b (x*y) := by
  refine ⟨hx.1.mul hy.1,fun i => ?_⟩
  rw [Matrix.mul_apply,sum_eq_single_of_mem i (mem_univ _),hx.2,hy.2,one_mul]
  intro j _ hj
  rcases lt_or_gt_of_ne (hb.ne hj) with h | h
  · rw [hx.1 h,zero_mul]
  · rw [hy.1 h,mul_zero]

theorem Uni.pow (hx : Uni b x) (hb : Function.Injective b) (n : ℕ) :
    Uni b (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Uni.one _
  | succ n ih => rw [pow_succ]; exact ih.mul hx hb

theorem Uni.inv [Fintype F] {u : UnitMat N F} (h : Uni b u.val)
    (hb : Function.Injective b) : Uni b (u⁻¹).val := by
  have he : u⁻¹ = u ^ (orderOf u - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',Nat.sub_add_cancel (orderOf_pos u),pow_orderOf_eq_one]
  rw [he,Units.val_pow_eq_pow_val]
  exact h.pow hb _

theorem Uni.lower_det [LinearOrder N] (hx : Uni OrderDual.toDual x) : x.det = 1 := by
  rw [det_of_isLowerTriangular _ hx.1]
  simp [hx.2]

theorem Uni.upper_det [LinearOrder N] (hx : Uni id x) : x.det = 1 := by
  rw [det_of_isUpperTriangular hx.1]
  simp [hx.2]

omit [Fintype N] in
theorem Uni.row [LinearOrder N] {i j : N} (h : j < i) (c : F) :
    Uni OrderDual.toDual (transvection i j c) := by
  refine ⟨blockTriangular_transvection (b := OrderDual.toDual) (i := i) (j := j) (by exact h.le) _,fun k => ?_⟩
  have hn : ¬ (i = k ∧ j = k) := fun he => h.ne (he.2.trans he.1.symm)
  simp [transvection,hn]

end
end Multiplicity.Blocks

