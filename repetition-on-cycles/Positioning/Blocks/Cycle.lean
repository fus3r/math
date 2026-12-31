import Positioning.Blocks.Distinct
import Mathlib.Logic.Equiv.Fin.Rotate

/-! A cyclic ordering and the partial products of a determinant-one
diagonal along that ordering. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {n : ℕ}

def turn (e : N ≃ Fin (n+1)) : Equiv.Perm N :=
  (e.trans (finRotate (n+1))).trans e.symm

omit [Fintype N] [DecidableEq N] in
theorem turn_next (e : N ≃ Fin (n+1)) (j : N) : e (turn e j) = e j + 1 := by
  simp [turn,finRotate_apply]

omit [Fintype N] [DecidableEq N] in
theorem turn_pow (e : N ≃ Fin (n+1)) (j : N) (k : Fin (n+1)) :
    e ((turn e ^ k.val) j) = e j + k := by
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [Fin.val_succ,pow_succ',Equiv.Perm.mul_apply,turn_next,← Fin.coeSucc_eq_succ]
    change e ((turn e ^ k.castSucc.val) j) + 1 = _
    rw [ih, add_assoc]

theorem partial_products (e : N ≃ Fin (n+1)) (r : N → Fˣ) (hr : ∏ i, r i = 1) :
    ∃ t : N → Fˣ, ∀ i, t (turn e i) = r i * t i := by
  let s := fun i => univ.filter (fun k => (e k).val < (e i).val)
  refine ⟨fun i => ∏ k ∈ s i, r k,fun i => ?_⟩
  dsimp only
  have hn : i ∉ s i := by simp [s]
  have hs : insert i (s i) = univ.filter (fun k => (e k).val ≤ (e i).val) := by
    ext k
    simp only [s,mem_insert,mem_filter,mem_univ,true_and]
    rw [le_iff_eq_or_lt,Fin.val_inj,e.injective.eq_iff]
  rw [← prod_insert hn,hs]
  by_cases hi : e i = Fin.last n
  · have h0 : s (turn e i) = ∅ := by
      ext k
      simp [s,turn_next,hi]
    have h1 : univ.filter (fun k => (e k).val ≤ (e i).val) = univ := by
      ext k
      simp [hi,Nat.le_of_lt_succ (e k).isLt]
    rw [h0,h1,prod_empty,hr]
  · have he : s (turn e i) = univ.filter (fun k => (e k).val ≤ (e i).val) := by
      ext k
      simp only [s,mem_filter,turn_next,Fin.val_add_one,ite_eq_right hi,Nat.lt_succ_iff]
    rw [he]

omit [Fintype N] in
theorem inc_id : Frames.inc F (id : N → N) = 1 := by
  ext i j
  rw [Frames.inc_apply,Matrix.one_apply]
  rfl

def perm (σ : Equiv.Perm N) : UnitMat N F where
  val := Frames.inc F σ
  inv := Frames.inc F σ.symm
  val_inv := by rw [Frames.inc_comp,Equiv.self_comp_symm,inc_id]
  inv_val := by rw [Frames.inc_comp,Equiv.symm_comp_self,inc_id]

end
end Multiplicity.Blocks

