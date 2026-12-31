import Positioning.Blocks.Cycle

/-! A cyclic permutation and a suitable partial-product diagonal
realize every determinant-one diagonal as a commutator. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

omit [DecidableEq N] in
theorem coordinates {x : N → F} (h : ∏ i, x i = 1) :
    ∃ r : N → Fˣ, (∀ i, (r i).val = x i) ∧ ∏ i, r i = 1 := by
  have hn := prod_ne_zero_iff.mp (h.trans_ne one_ne_zero)
  let r := fun i => Units.mk0 (x i) (hn i (mem_univ i))
  refine ⟨r,fun _ => rfl,Units.ext ?_⟩
  change Units.coeHom F (∏ i, r i) = 1
  rw [map_prod]
  exact h

theorem diagonal_comm [Nonempty N] {x : N → F} (h : ∏ i, x i = 1) :
    ∃ a c : UnitMat N F, diagonal x = (⁅a,c⁆).val := by
  obtain ⟨r,hr,hr'⟩ := coordinates h
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := N)).ne'
  let e := Fintype.equivFinOfCardEq hn
  obtain ⟨t,ht⟩ := partial_products e r hr'
  let P : UnitMat N F := perm (turn e)
  have he : diag t * P = P * (diag r * diag t) := by
    apply Units.ext
    ext i j
    change (diagonal (fun k => (t k).val) * Frames.inc F (turn e)) i j =
      (Frames.inc F (turn e) * (diagonal (fun k => (r k).val) * diagonal (fun k => (t k).val))) i j
    rw [diagonal_mul,diagonal_mul_diagonal,mul_diagonal,Frames.inc_apply]
    by_cases hij : i = turn e j
    · simp [hij,ht]
    simp [hij]
  have hc : ⁅P⁻¹,diag t⁆ = diag r := by
    rw [commutatorElement_def,inv_inv,mul_assoc P⁻¹,he,inv_mul_cancel_left,mul_inv_cancel_right]
  refine ⟨P⁻¹,diag t,?_⟩
  rw [hc]
  change diagonal x = diagonal (fun i => (r i).val)
  simp only [hr]

end
end Multiplicity.Blocks

