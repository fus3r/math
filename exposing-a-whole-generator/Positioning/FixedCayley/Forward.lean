import Positioning.FixedCayley.Masks

/-! Splitting each generator into the forward shift and the adjoint
of the opposite forward shift. Each step away from the root has a
unique terminal cone. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open FreeGroup
open scoped InnerProductSpace

def symbol (j : Symbol) : Word := FreeGroup.mk [j]
def opposite (j : Symbol) : Symbol := (j.1,!j.2)
def forward (j : Symbol) := mask j * shift (symbol j)

@[simp] theorem opposite_twice (j : Symbol) : opposite (opposite j) = j := by simp [opposite]
@[simp] theorem symbol_inv (j : Symbol) : (symbol j)⁻¹ = symbol (opposite j) := by
  simp [symbol,opposite,inv_mk,invRev]

theorem symbol_word (j : Symbol) (u : Word) :
    (symbol j * u).toWord = if u.toWord.head? = some (opposite j) then u.toWord.tail
      else j :: u.toWord := toWord_mk_mul_eq _ _ _

theorem cancels_length {j : Symbol} {u : Word} (h : u.toWord.head? = some j) :
    ((symbol j)⁻¹*u).toWord.length < u.toWord.length := by
  rw [symbol_inv,symbol_word,opposite_twice,ite_eq_left h,List.length_tail]
  obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp h
  rw [hl,List.length_cons]; omega

theorem side_iff (j : Symbol) (w : Word) :
    w.toWord.head? = some j ↔ ((symbol j)⁻¹*w).toWord.head? ≠ some (opposite j) := by
  constructor
  · intro h h'
    have hc := cancels_length h'
    rw [← symbol_inv,inv_inv,mul_inv_cancel_left] at hc
    exact (cancels_length h).asymm hc
  intro h
  by_contra hn
  rw [symbol_inv,symbol_word,opposite_twice,ite_eq_right hn] at h
  exact h rfl

theorem forward_alt (j : Symbol) : forward j = shift (symbol j) * (1-mask (opposite j)) := by
  ext x w
  rw [forward,mul_apply_eq_comp,mul_apply_eq_comp,mask_apply,shift_apply,shift_apply,
    sub_apply,one_apply_eq_self,lp.coeFn_sub,Pi.sub_apply,mask_apply]
  by_cases h : w.toWord.head? = some j
  · rw [ite_eq_left h,ite_eq_right ((side_iff _ _).mp h),sub_zero]
  · have hh := not_not.mp (mt (side_iff j w).mpr h)
    rw [ite_eq_right h,ite_eq_left hh,sub_self]

theorem mask_forward (j : Symbol) : mask j * forward j = forward j := by
  rw [forward,← mul_assoc,mask_sq]

theorem mask_forward_orth {j k : Symbol} (h : j ≠ k) : mask j * forward k = 0 := by
  rw [forward,← mul_assoc,mask_orth h,zero_mul]

theorem forward_star (j : Symbol) :
    star (forward j) = shift (symbol (opposite j)) * mask j := by
  rw [forward,star_mul,shift_star,symbol_inv,(mask_sa j).star_eq]

theorem forward_star_self (j : Symbol) :
    star (forward j) * forward j = 1-mask (opposite j) := by
  rw [forward_star,mul_assoc,mask_forward,forward_alt,← mul_assoc,← _root_.map_mul,
    ← symbol_inv,inv_mul_cancel,_root_.map_one,one_mul]

theorem forward_star_orth {j k : Symbol} (h : j ≠ k) :
    star (forward j) * forward k = 0 := by
  rw [forward_star,mul_assoc,mask_forward_orth h,mul_zero]

theorem forward_star_root (j : Symbol) : star (forward j) root = 0 := by
  rw [forward_star,mul_apply_eq_comp,mask_root,map_zero]

theorem shift_decomp (j : Symbol) :
    shift (symbol j) = forward j + star (forward (opposite j)) := by
  rw [forward_star,opposite_twice,forward_alt,mul_sub,mul_one,sub_add_cancel]

theorem form_star_tree (A : TreeOp) (x : Tree) : form (star A) x = form A x := by
  rw [form_pair,pair_comm,pair,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]; rfl

theorem star_energy (A : TreeOp) (x : Tree) : form (star A * A) x = ‖A x‖^2 := by
  rw [form_pair,mul_apply_eq_comp,pair,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  exact inner_self_eq_norm_sq _

theorem forward_energy (j : Symbol) (x : Tree) :
    ‖forward j x‖^2 = ‖x‖^2 - form (mask (opposite j)) x := by
  rw [← star_energy,forward_star_self,form_sub,form_one]

theorem forward_bound (j : Symbol) (x : Tree) :
    |form (forward j) x| ≤ ‖forward j x‖ * ‖mask j x‖ := by
  have he : pair (forward j x) (mask j x) = form (forward j) x := by
    rw [← adj_pair (mask_sa j),← mul_apply_eq_comp,mask_forward]; rfl
  rw [← he]
  exact abs_pair_le _ _

end
end FixedCayley
