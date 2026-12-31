import Positioning.Expansion.Spanning
import Positioning.Draw.Choose
import Positioning.Differences.Determinant

/-! A nonzero determinant certificate for generation, of degree
independent of the prime when the block size is fixed. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words Matrix Blocks
open scoped Matrix
variable {N : Type} [Fintype N] [DecidableEq N] {n p : ℕ} [Fact p.Prime]

open Differences Layers

def basisTest (e : N ≃ Fin (n+1)) (X : Bool → Mat N (ZMod p)) : Mat (N × N) (ZMod p) :=
  Matrix.of fun i j => word X (monomial e j) i.1 i.2

theorem certificate (e : N ≃ Fin (n+1)) :
    basisTest e (witness e p) = 1 := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp [basisTest,witness_eq,Matrix.one_apply,Matrix.single_apply,eq_comm]

theorem generates (e : N ≃ Fin (n+1)) {X : Bool → Mat N (ZMod p)}
    (h : (basisTest e X).det ≠ 0) : Generates X := by
  intro d hd
  apply LinearMap.ext
  intro a
  obtain ⟨c,hc⟩ := mulVec_surjective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
    (fun k => a k.1 k.2)
  have he : a = ∑ k, c k • word X (monomial e k) := by
    ext i j
    rw [Matrix.sum_apply]
    have ht := congrFun hc (i,j)
    simpa only [mulVec,dotProduct,basisTest,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      mul_comm] using ht.symm
  rw [he,map_sum]
  simp [hd]

theorem word_degree (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N]
    (w : List Bool) : Entries w.length (fun X : Bool → Mat N (ZMod p) => word X w) := by
  induction w with
  | nil => exact entries_const _ _
  | cons a w ih =>
    have ht : Entries 1 (fun X : Bool → Mat N (ZMod p) => X a) :=
      fun i j => Differences.linear _ (fun _ _ => rfl)
    rw [List.length_cons,Nat.add_comm]
    exact ht.mul ih

theorem generic (e : N ≃ Fin (n+1)) :
    Draw.miss (Generates (N := N) (p := p)) ≤ failure p ((2*n+1)*Fintype.card (N × N)) := by
  have he : Entries (2*n+1) (basisTest (p := p) e) := fun i j =>
    ((word_degree p N _).mono (monomial_length e j)) i.1 i.2
  have hh := roots he.det ⟨witness e p,by rw [certificate,det_one]; exact one_ne_zero⟩
  refine le_trans (expect_le_expect (fun X _ => ?_)) hh
  by_cases h : (basisTest e X).det = 0
  · rw [flag_true h]; unfold flag; split <;> norm_num
  rw [flag_false h,flag_false (not_not.mpr (generates e h))]

end
end Multiplicity.Expansion

