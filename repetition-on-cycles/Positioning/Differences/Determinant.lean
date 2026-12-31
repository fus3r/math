import Positioning.Differences.ProductTest
import Positioning.Differences.Vector
import Positioning.Differences.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Extending an identity on the special linear group to all matrices.
First vary the column scales. Then use the zero bound on the singular
set and on the proposed identity. -/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {N U W F : Type*} [DecidableEq N] [Field F] {s : Finset N} {d : ℕ}

variable [AddCommMonoid W] [Fintype N]

omit [Fintype N] in
theorem Degree.finprod (s : Finset N) (f : N → W → F) (h : ∀ i ∈ s, Degree d (f i)) :
    Degree (d*s.card) (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact constant _ _
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    simp only [card_insert_of_notMem hi,prod_insert hi,Nat.mul_succ]
    rw [Nat.add_comm]
    exact h.1.mul (ih h.2)

open Matrix

theorem Entries.det {P : W → Matrix N N F} (h : Entries d P) :
    Degree (d*Fintype.card N) (fun t => (P t).det) := by
  simp only [Matrix.det_apply']
  apply Degree.sum
  intro σ _
  have hh := Degree.finprod univ (fun i t => P t (σ i) i) (fun i _ => h _ _)
  rw [card_univ] at hh
  exact hh.scale _

theorem column_sum (A : Matrix N N F) (x : N → Fˣ) :
    (∑ i, A * Matrix.single i i (x i).val) = A * diagonal (fun i => (x i).val) := by
  rw [← Matrix.mul_sum]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp [Matrix.sum_apply,Matrix.single_apply]
  · have hh (k : N) : ¬(k = i ∧ k = j) := by grind
    simp [Matrix.sum_apply,hh,h]

variable {p : ℕ} [Fact p.Prime] {f : Matrix N N (ZMod p) → ZMod p}

theorem extend_invertible (h : Degree d f) (hn : 2*(d+1) ≤ Fintype.card N)
    (hz : ∀ A, A.det = 1 → f A = 0) (A : Matrix N N (ZMod p)) (ha : A.det ≠ 0) :
    f A = 0 := by
  have hc : (Fintype.card (ZMod p)ˣ : ZMod p) ≠ 0 := by
    rw [ZMod.card_units,ne_eq,ZMod.natCast_eq_zero_iff]
    have := (Fact.out : p.Prime).one_lt
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  let a := fun i : N => fun u : (ZMod p)ˣ => A * Matrix.single i i u.val
  have hi := interaction_sum h univ a
  have ht := product_test hc hi (by simpa using hn) (Units.mk0 A.det ha)⁻¹
  have hu : ∀ x : N → (ZMod p)ˣ, (∏ i, x i) = (Units.mk0 A.det ha)⁻¹ →
      f (∑ i, a i (x i)) = 0 := by
    intro x hx
    apply hz
    unfold a
    rw [column_sum,det_mul,det_diagonal,← Units.coe_prod,hx]
    exact mul_inv_cancel₀ ha
  have he := ht hu (fun _ => 1)
  unfold a at he
  rw [column_sum] at he
  simpa only [Units.val_one,diagonal_one,Matrix.mul_one] using he

end
end Multiplicity.Differences
