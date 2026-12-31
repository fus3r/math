import Positioning.Blocks.Reduce
import Positioning.Blocks.Corner

/-! Block Gaussian elimination reduces the cost bound to the final
corner of determinant one. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

theorem Done.eliminate [Fintype F] (h : Done s g) (hc : Cheap f d) (hd : 0 ≤ d)
    (hp : ∀ i : B, ∀ a : Mat N F, a.det = 1 → Price f i a (72*d)) :
    f g ≤ ((2*Fintype.card B + 2)*s.card + 72)*d := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : g = 1 := ext fun i j => (h j (by simp) i).trans (one i j).symm
    rw [he,map_one_eq_zero]
    positivity
  | @insert j s hj ih =>
    have hj' : j ∈ insert j s := mem_insert_self _ _
    by_cases hs : s.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      obtain ⟨a,ha,ha'⟩ := h.reduce hc hd hj' (mem_insert_of_mem hi) hij
      rw [erase_insert hj] at ha'
      rw [card_insert_of_notMem hj,Nat.cast_succ]
      linarith [ih ha']
    rw [not_nonempty_iff_eq_empty.mp hs] at h hj' ⊢
    obtain ⟨a,ha,ha',hu⟩ := h.unit hc hj'
    obtain ⟨b,hb,hb',_,h0⟩ := ha'.clear hc hd hj' hu univ
    have he := last hb' (fun i => h0 i (mem_univ _))
    have ht := b.property
    rw [he,corner_det] at ht
    have hq := (hp j _ ht).bound he
    rw [card_univ] at hb
    simp only [erase_insert,notMem_empty,not_false_eq_true,card_empty,Nat.cast_zero,
      zero_mul,add_zero] at ha
    rw [card_insert_of_notMem (notMem_empty _),card_empty,zero_add,Nat.cast_one]
    have hn : 0 ≤ (Fintype.card B : ℝ) * d := by positivity
    linarith

end
end Multiplicity.Blocks

