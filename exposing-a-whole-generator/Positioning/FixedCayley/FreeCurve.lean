import Positioning.FixedCayley.FreeBend
import Positioning.FixedCayley.Green

/-! Quadratic perturbation cost at the free edge. A resolvent applied
to the root has norm at most the inverse square root of the gap. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring Real

variable {F B A R : TreeOp} {v k₀ b t w z : ℝ} {k : ℕ}

theorem free_edge_perturb (hF : ∀ x : Tree,
    |form F x| + (pair x root)^2 + ‖sector 0 x‖^2 ≤ b * ‖x‖^2)
    (hB : (1-sector 0)*B*(1-sector 0) = 0)
    (hv : 0 ≤ v) (hw : (v*‖B‖)^2 ≤ w) (x : Tree) :
    form (F+v • B) x + (pair x root)^2 ≤ (b+w)*‖x‖^2 := by
  rw [form_add,tree_form_smul]
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (off_form hB x)) hv
  linarith only [hF x,le_abs_self (form F x),hh,
    sq_nonneg (‖sector 0 x‖-v*‖B‖*‖x‖),mul_le_mul_of_nonneg_right hw (sq_nonneg ‖x‖)]

theorem curved_root (hF : ∀ x : Tree,
    |form F x| + (pair x root)^2 + ‖sector 0 x‖^2 ≤ b * ‖x‖^2)
    (hr : sector 0 * R * sector 0 = t • sector 0)
    (hv : 0 ≤ v) (hw : (v*‖bend (branch 0) R t‖)^2 ≤ w) (x : Tree) :
    form (perturb F (branch 0) R t v) x + (pair x root)^2 ≤ (b+w)*‖x‖^2 :=
  free_edge_perturb hF (bend_complement hr) hv hw x

def RootBound (F : TreeOp) (b : ℝ) : Prop :=
  ∀ x, form F x + (pair x root)^2 ≤ b*‖x‖^2

theorem RootBound.upper (h : RootBound F b) : Upper F b :=
  fun x => (le_add_of_nonneg_right (sq_nonneg _)).trans (h x)

theorem RootBound.mean (h : RootBound F b) (hz : b < z) :
    FixedCayley.mean (inverse (gap z F)) ≤ 1 := by
  apply mean_le_one (gap_lower h.upper z) (sub_pos.mpr hz)
  intro x
  rw [form_gap]
  linarith [h x,mul_le_mul_of_nonneg_right hz.le (sq_nonneg ‖x‖)]

theorem RootBound.res_root (h : RootBound F b) (hw : 0 < w) (hz : b+w ≤ z) :
    ‖inverse (gap z F) root‖ ≤ (√w)⁻¹ := by
  have hh := (gap_lower h.upper z).mono (show w ≤ z-b by linarith)
  have he := hh (inverse (gap z F) root)
  rw [form_pair,unit_apply_inverse (hh.unit hw),pair_comm] at he
  have hl := he.trans (h.mean (by linarith))
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),inv_pow,sq_sqrt hw.le,← one_div,le_div_iff₀ hw]
  rwa [mul_comm]

theorem RootBound.trace (h : RootBound F b) (hF : IsSelfAdjoint F) (hw : 0 < w)
    (hz : b+w ≤ z) (A : TreeOp) :
    FixedCayley.mean (inverse (gap z F)*A) ≤ (√w)⁻¹*‖A‖ := by
  rw [FixedCayley.mean,form_pair,mul_apply_eq_comp,adj_pair (adj_inv (adj_gap hF z)),pair_comm]
  apply (pair_le _ _).trans
  exact mul_le_mul (h.res_root hw hz) ((A.le_opNorm _).trans_eq (by rw [root_norm,mul_one]))
    (norm_nonneg _) (by positivity)

theorem tree_perturb_sa (hF : IsSelfAdjoint F) (hA : IsSelfAdjoint A)
    (hR : IsSelfAdjoint R) (t v : ℝ) : IsSelfAdjoint (perturb F A R t v) := by
  have hb : IsSelfAdjoint (A*R*A) := by
    rw [isSelfAdjoint_iff,star_mul,star_mul,hA.star_eq,hR.star_eq,mul_assoc]
  exact hF.add (tree_smul_sa ((tree_smul_sa (IsSelfAdjoint.one _) _).sub hb) _)

end
end FixedCayley
