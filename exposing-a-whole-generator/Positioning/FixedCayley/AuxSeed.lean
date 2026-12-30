import Positioning.FixedCayley.AuxGain
import Positioning.FixedCayley.AuxPoly

/-! Initial rank control for the auxiliary walk. We shift both models
by 4I so that an upper edge estimate controls the free operator norm. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {k n : ℕ} {u : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {H A : Op E}

namespace Auxiliary
variable (h : Auxiliary k) (ht : TailBound k) (hu : |u| = light k)
include h ht hu

theorem sub_res_error (hn : n ≤ k) (hh : ‖H‖ ≤ barrier k n + roughError k) :
    ‖inverse (gap (shiftedEdge k u n) H) - truncation H (shiftedEdge k u n) k‖ ≤
      startWidth k/16 := by
  have hd := h.sub.deficit hu hn (upper_of_norm hh)
  have he := h.sub.pos
  have hp : 0 < (displacement k)^2/4 := by positivity
  have hz : 0 < shiftedEdge k u n := zero_lt_one.trans_le (h.shifted_lower hu hn)
  refine (truncation_error (hd.unit hp) hz ?_ ((hd.inv_norm hp).trans h.bound) k).trans ht
  rw [inv_mul_le_iff₀ hz]
  linarith [h.sub.edge hu hn,h.sub.rough,mul_le_mul_of_nonneg_right
    (h.shifted_upper hu hn) (sq_nonneg (displacement k))]

theorem poly_error (hn : n ≤ k) (hh : ‖H‖ ≤ barrier k n + roughError k) (ha : ‖A‖ ≤ 2) :
    ‖(curved k u n H A + (4:ℝ) • (1 : Op E)) -
      (perturb H A (truncation H (shiftedEdge k u n) k) (1-displacement k)
        (curvatureWeight k) + (4:ℝ) • (1 : Op E))‖ ≤ startWidth k/4 := by
  have he := norm_scaled (norm_prod (norm_prod ha (h.sub_res_error ht hu hn hh)) ha)
    (curvatureWeight k)
  rw [abs_of_pos h.scale.vpos] at he
  rw [add_sub_add_right_eq_sub,curved,perturb,perturb,add_sub_add_left_eq_sub,← smul_sub,
    bend,bend,sub_sub_sub_cancel_left,← sub_mul,← mul_sub,← neg_sub, mul_neg,neg_mul,
    smul_neg,norm_neg]
  linarith [mul_le_mul_of_nonneg_right h.scale.vsmall (startWidth_pos h.two).le]

theorem poly_norm (hn : n ≤ k) :
    ‖freePoly k u n‖ ≤ auxLevel k n + 4 + startWidth k/4 := by
  have he : ‖freeAux k u n + (4:ℝ) • (1 : TreeOp) - freePoly k u n‖ ≤ startWidth k/4 :=
    h.poly_error ht hu hn ((treeCore_norm h.two hu n).trans
      (le_add_of_nonneg_right h.sub.rough_pos.le)) (branch_norm 0)
  rw [norm_sub_rev] at he
  exact (norm_le_insert' _ _).trans (add_le_add (h.free_shift_norm hu hn) he)

theorem seed (hs : ShortTest k) : AuxSeed k u := by
  intro n hn
  have hk := h.sub.large
  have hw : startWidth k ≤ 1 := h.seed_width.trans h.scale.small
  apply moment_seed (by omega) (hs (n+1) (by omega)) (h.manage hu hn)
    (auxPoly_sa k u n) (h.poly_norm ht hu hn)
    (by linarith [h.level_lower n,startWidth_pos h.two]) (by linarith [h.level_upper hn])
  filter_upwards [core_norm h.rough h.two hu hn] with t hd i y
  have he : ‖(auxWalk k u n t i + (4:ℝ) • (1 : Op (Space t.1 i))) - auxPoly k u n t i‖ ≤
      startWidth k/4 := by
    rw [auxPoly_apply]
    exact h.poly_error ht hu hn (hd i) (special_norm _ _ _)
  have hh := upper_of_norm he y
  rw [form_sub,form_add,form_smul,form_one] at hh
  rw [form_sub]
  linarith

end Auxiliary

end
end FixedCayley
