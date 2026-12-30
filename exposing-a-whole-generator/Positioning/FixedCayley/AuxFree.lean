import Positioning.FixedCayley.AuxWalk

/-! Spectral estimates for the free perturbed walk. The upper resolvent
is approximated simultaneously at exactly the threshold used by the rank
tests. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring Real
variable {k n : ℕ} {u x : ℝ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def auxC (k : ℕ) (u : ℝ) (n : ℕ) (x : ℝ) :=
  invField (clipped (auxWalk_sa k u n) (auxLevel k n+x) (auxWidth k))
def freeC (k : ℕ) (u : ℝ) (n : ℕ) (x : ℝ) :=
  inverse (gap (auxLevel k n+x) (freeAux k u n))

namespace Auxiliary
variable (h : Auxiliary k)
include h

theorem bend_bound {A R : Op E} (hA : ‖A‖ ≤ 2) (hR : ‖R‖ ≤ auxCap k) :
    ‖bend A R (1-displacement k)‖ ≤ 6*auxCap k := by
  linarith [bend_norm hA hR h.tpos.le h.tle,h.scale.cap]

theorem perturb_small {A R : Op E} (hA : ‖A‖ ≤ 2) (hR : ‖R‖ ≤ auxCap k) :
    ‖curvatureWeight k • bend A R (1-displacement k)‖ ≤ 1 := by
  have hh := norm_scaled (h.bend_bound hA hR) (curvatureWeight k)
  rw [abs_of_pos h.scale.vpos] at hh
  linarith [h.scale.norm]

theorem c_norm (u : ℝ) (n : ℕ) (x : ℝ) (t : Draw (n+1)) (i : Index t.1) :
    ‖auxC k u n x t i‖ ≤ (auxWidth k)⁻¹ := clip_inverse_bound _ _ h.scale.wpos

variable (hu : |u| = light k) (hn : n ≤ k)
include hu hn

theorem free_root : RootBound (freeAux k u n) (auxLevel k n) := by
  have he (y : Tree) :
      |form (treeCore u n) y| + (pair y root)^2 + ‖sector 0 y‖^2 ≤ barrier k n * ‖y‖^2 := by
    have hh := freeSum_unused (indices_miss n) (fun _ => u) y
    rw [treeEdge_const _ h.two hu,indices_card] at hh
    rwa [treeCore_eq]
  have hr := compress_away (h.subRes_away hu hn)
  rw [h.freeRes_mean hu hn] at hr
  have hd := h.bend_bound (branch_norm 0) (h.freeRes_norm hu hn)
  have hv := h.scale.vpos
  have hw : (curvatureWeight k * ‖bend (branch 0) (freeRes k u n) (1-displacement k)‖)^2
      ≤ auxWidth k := by
    apply le_trans _ h.scale.edge
    apply pow_le_pow_left₀ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hd hv.le]
  intro y
  exact (curved_root he hr hv.le hw y).trans
    (mul_le_mul_of_nonneg_right (h.level _) (sq_nonneg _))

theorem free_norm : ‖freeAux k u n‖ ≤ 4 := by
  have hh := h.perturb_small (branch_norm 0) (h.freeRes_norm hu hn)
  exact (norm_add_le_of_le ((treeCore_norm h.two hu n).trans (barrier_le_three h.two hn))
    hh).trans (by norm_num)

theorem free_shift_norm : ‖freeAux k u n + (4:ℝ) • (1 : TreeOp)‖ ≤ auxLevel k n + 4 := by
  have ha := tree_smul_sa (IsSelfAdjoint.one (TreeOp)) 4
  apply norm_of_forms ((freeAux_sa k u n).add ha) (by linarith [h.level_lower n])
  · intro y
    rw [form_add,tree_form_smul,form_one,add_mul]
    exact add_le_add (h.free_root hu hn |>.upper y) le_rfl
  · intro y
    have he := (abs_le.mp (form_bound (freeAux k u n) y)).1
    rw [form_add,tree_form_smul,form_one]
    linarith [mul_le_mul_of_nonneg_right (h.free_norm hu hn) (sq_nonneg ‖y‖),
      mul_le_mul_of_nonneg_right (h.level_lower n) (sq_nonneg ‖y‖),sq_nonneg ‖y‖]

variable (hx : auxWidth k ≤ x)
include hx

theorem c_even : PairedEven (auxC k u n x) (freeC k u n x) :=
  (h.auxWalk_even hu hn).clip_inv (even_language _) (auxWalk_sa _ _ _) (freeAux_sa _ _ _)
    h.scale.wpos ((h.free_root hu hn).upper.mono (by linarith))

theorem c_mean : mean (freeC k u n x) ≤ 1 :=
  (h.free_root hu hn).mean (by linarith [h.scale.wpos])

theorem sandwich_mean :
    mean (freeRes k u n * branch 0 * freeC k u n x * branch 0 * freeRes k u n)
      ≤ (√(auxWidth k))⁻¹ * (4*(auxCap k)^2) := by
  have hR := (h.subRes_even hu hn).coupled
  have hA := (special_odd n).coupled
  have hC := (h.c_even hu hn hx).coupled
  rw [mul_assoc (freeRes k u n * branch 0) _ (branch 0),
    mul_assoc (freeRes k u n * branch 0), (hR.prod hA).cyclic ((hC.prod hA).prod hR)]
  simp only [mul_assoc]
  refine ((h.free_root hu hn).trace (freeAux_sa _ _ _) h.scale.wpos
    (add_le_add_right hx _) _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := h.freeRes_norm hu hn
  exact (norm_prod (branch_norm 0) (norm_prod hr (norm_prod hr (branch_norm 0)))).trans_eq (by ring)
end Auxiliary

end
end FixedCayley
