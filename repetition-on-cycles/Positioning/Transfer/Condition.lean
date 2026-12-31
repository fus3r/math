import Positioning.Transfer.Symmetric

/-! Conditioning the uniform symmetric triple on admissibility. The
finite-population operator is zero off this event. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

open Layers

def valid (v : Raw n p) := Admissible v.val

def tag (a : Alphabet n p) (v : Raw n p) : Alphabet n p :=
  if h : valid v then ⟨v.val,h⟩ else a

theorem tag_val (a : Alphabet n p) {v : Raw n p} (h : valid v) : (tag a v).val = v.val := by
  rw [tag,dite_eq_left h]

def pack (n p : ℕ) [Fact p.Prime] : {v : Raw n p // valid v} ≃ Alphabet n p where
  toFun x := ⟨x.val.val,x.property⟩
  invFun a := ⟨inclRaw a,a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fraction (n p : ℕ) [Fact p.Prime] := (Fintype.card (Alphabet n p) : ℝ) / Fintype.card (Raw n p)

theorem conditional (a : Alphabet n p) (g : Alphabet n p → ℝ) :
    (𝔼 v : Raw n p, if valid v then g (tag a v) else 0) = fraction n p * 𝔼 i, g i := by
  have : Nonempty (Alphabet n p) := ⟨a⟩
  let f := fun v : Raw n p => if valid v then g (tag a v) else 0
  have hz : (∑ v : {v : Raw n p // ¬valid v}, f v.val) = 0 :=
    sum_eq_zero fun v _ => ite_eq_right v.property
  have he : (∑ v : {v : Raw n p // valid v}, f v.val) = ∑ i, g i := by
    refine Fintype.sum_equiv (pack n p) _ _ fun v => ?_
    rw [show f v.val = _ from ite_eq_left v.property]
    exact congrArg g (Subtype.ext (tag_val a v.property))
  have ht := Fintype.sum_subtype_add_sum_subtype valid f
  rw [hz,he,add_zero] at ht
  change (𝔼 v, f v) = _
  rw [Fintype.expect_eq_sum_div_card,← ht,Fintype.expect_eq_sum_div_card,fraction]
  field_simp

theorem fraction_eq (a : Alphabet n p) :
    fraction n p = 1 - Draw.miss (valid (n := n) (p := p)) := by
  have : Nonempty (Alphabet n p) := ⟨a⟩
  have he := conditional a (fun _ => 1)
  have ht (v : Raw n p) : (if valid v then (1:ℝ) else 0) = 1 - flag (¬valid v) := by
    by_cases h : valid v <;> simp [h,flag]
  simpa only [ht,expect_sub_distrib,Fintype.expect_const,mul_one,Draw.miss] using he.symm

theorem miss_valid (hn : n ≤ p) :
    Draw.miss (valid (n := n) (p := p)) ≤ Differences.failure p (testDegree n) := by
  have ht := bad_bound hn
  rw [Fintype.card_subtype] at ht
  have he : (𝔼 v : Raw n p, flag (bad v)) ≤ Differences.failure p (testDegree n) := by
    rw [Fintype.expect_eq_sum_div_card]
    simpa only [flag,sum_boole] using ht
  refine le_trans (expect_le_expect (fun v _ => ?_)) he
  by_cases hv : bad v
  · rw [flag_true hv]; unfold flag; split <;> norm_num
  have hg : valid v := (test_imp v.property.1 v.property.2 hv).1
  rw [flag_false hv,flag_false (not_not.mpr hg)]

end
end Multiplicity.Transfer

