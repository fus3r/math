import Positioning.FixedCayley.Shear
import Positioning.FixedCayley.Fibers
import Mathlib.Tactic.LinearCombination

/-! For g with nonzero upper right entry, a commuting matrix is
determined up to at most two choices by its upper right entry. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {g x y : SL p}

theorem sl_det (x : SL p) : x 0 0*x 1 1-x 0 1*x 1 0 = 1 :=
  (Matrix.det_fin_two x.val).symm.trans x.property

theorem sl_mul (x y : SL p) (i j : Fin 2) :
    (x*y) i j = x i 0*y 0 j+x i 1*y 1 j := by
  change (x.val*y.val) i j = _
  rw [Matrix.mul_apply,Fin.sum_univ_two]

theorem centralizer_eq (hg : g 0 1 ≠ 0) (hx : x*g = g*x) (hy : y*g = g*y)
    (he : x 0 1 = y 0 1) :
    x 1 0 = y 1 0 ∧ x 1 1 - x 0 0 = y 1 1 - y 0 0 := by
  have ha (j : Fin 2) := congrArg (fun t : SL p => t 0 j) hx
  have hb (j : Fin 2) := congrArg (fun t : SL p => t 0 j) hy
  simp only [sl_mul,he] at ha hb
  constructor
  · apply mul_left_cancel₀ hg
    linear_combination hb 0 - ha 0
  · apply mul_left_cancel₀ hg
    linear_combination hb 1 - ha 1 - (g 0 0)*he

theorem centralizer_choice (hg : g 0 1 ≠ 0) (hx : x*g = g*x) (hy : y*g = g*y)
    (he : x 0 1 = y 0 1) : x 0 0 = y 0 0 ∨ x 0 0 = -y 1 1 := by
  obtain ⟨hl,hd⟩ := centralizer_eq hg hx hy he
  have h := sl_det x
  rw [he,hl] at h
  have ha : (x 0 0 - y 0 0)*(x 0 0 + y 1 1) = 0 := by
    linear_combination h - sl_det y - (x 0 0)*hd
  exact (mul_eq_zero.mp ha).imp sub_eq_zero.mp eq_neg_iff_add_eq_zero.mpr

theorem centralizer_unique (hg : g 0 1 ≠ 0) (hx : x*g = g*x) (hy : y*g = g*y)
    (he : x 0 1 = y 0 1) (ha : x 0 0 = y 0 0) : x = y := by
  obtain ⟨hl,hd⟩ := centralizer_eq hg hx hy he
  rw [ha] at hd
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact ha
  · exact he
  · exact hl
  · exact sub_left_inj.mp hd

theorem centralizer_card (hg : g 0 1 ≠ 0) :
    (univ.filter fun x => x*g = g*x).card ≤ 2*(p:ℕ) := by
  conv_rhs => rw [← ZMod.card (p:ℕ)]
  apply card_by_fibers _ (fun x : SL p => x 0 1)
  intro b
  apply fiber_from_point
  intro y hy
  simp only [mem_filter,mem_univ,true_and] at hy
  refine le_trans (card_le_card_of_injOn (fun x : SL p => x 0 0) ?_ ?_)
    (card_le_two (a := y 0 0) (b := -y 1 1))
  · intro x hx
    simp only [mem_coe,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at hx ⊢
    exact centralizer_choice hg hx.1 hy.1 (hx.2.trans hy.2.symm)
  · intro x hx z hz
    simp only [mem_coe,mem_filter,mem_univ,true_and] at hx hz
    exact centralizer_unique hg hx.1 hz.1 (hx.2.trans hz.2.symm)

end
end FixedCayley
