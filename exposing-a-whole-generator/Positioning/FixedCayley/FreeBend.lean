import Positioning.FixedCayley.Compression
import Positioning.FixedCayley.Curvature

/-! On the free space, the perturbation vanishes when compressed off
the distinguished cone. The edge estimate can therefore absorb its
quadratic cost while preserving the full root contribution. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD


theorem bend_vanish {P O R : TreeOp} {t : ℝ} (hp : IsSelfAdjoint P) (hs : P*P = P)
    (ho : P*O = O) (he : star O*O = 1+1-P) (hr : P*R*P = t • P) :
    (1-P)*bend (O+star O) R t*(1-P) = 0 := by
  have ha : star O*P = star O := by
    simpa only [star_mul,hp.star_eq] using congrArg star ho
  have hb : (1-P)*(O+star O) = (1-P)*star O := by
    rw [mul_add,sub_mul,one_mul,ho,sub_self,zero_add]
  have hc : (O+star O)*(1-P) = O*(1-P) := by
    rw [add_mul,mul_sub (star O),mul_one,ha,sub_self,add_zero]
  have hd : star O*R*O = t • (1+1-P) := by
    calc
      _ = star O*(P*R*P)*O := by rw [← mul_assoc,← mul_assoc,ha,mul_assoc _ P,ho]
      _ = _ := by rw [hr,mul_smul_comm,ha,smul_mul_assoc,he]
  have hx : (1-P)*(1+1-P)*(1-P) = (1-P)+(1-P) := by
    rw [mul_sub (1-P),mul_add,mul_one,sub_mul (1 : TreeOp) P P,one_mul,hs,sub_self,sub_zero,
      add_mul,proj_complement_sq hs]
  rw [bend,mul_sub (1-P),sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,proj_complement_sq hs,
    ← mul_assoc (1-P),← mul_assoc (1-P),hb,mul_assoc _ (O+star O) (1-P),hc,
    ← mul_assoc _ O (1-P), mul_assoc (1-P) (star O),mul_assoc (1-P) (star O*R),hd,
    mul_smul_comm,smul_mul_assoc,hx]
  module

theorem bend_complement {R : TreeOp} {t : ℝ} (hr : sector 0 * R * sector 0 = t • sector 0) :
    (1-sector 0)*bend (branch 0) R t*(1-sector 0) = 0 := by
  rw [branch_decomp]
  exact bend_vanish (sector_sa _) (sector_sq _) (sector_outward _) (outward_star_self _) hr

theorem off_form {B : TreeOp} (h : (1-sector 0)*B*(1-sector 0) = 0) (x : Tree) :
    |form B x| ≤ 2*‖B‖*‖sector 0 x‖*‖x‖ := by
  let L : TreeOp := 1-sector 0
  have hl := proj_complement_sa (sector_sa 0)
  have he : x - sector 0 x = L x := rfl
  have hx : ‖L x‖ ≤ ‖x‖ := by
    rw [← he,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),proj_complement (sector_sa 0)
      (sector_sq 0),proj_form (sector_sa _) (sector_sq _)]
    exact sub_le_self _ (sq_nonneg _)
  have hz : pair (B (L x)) (L x) = 0 := by
    change pair (B (L x)) ((1-sector 0) x) = 0
    rw [← adj_pair hl]
    change pair (((1-sector 0)*B*(1-sector 0)) x) x = 0
    rw [h]; simp [pair]
  have hf : form B x = pair (B (sector 0 x)) x + pair (B (L x)) (sector 0 x) := by
    rw [← he,map_sub,pair_sub_left,pair_sub_right,pair_sub_right] at hz
    rw [form_pair,← he,map_sub,pair_sub_left]
    linarith
  rw [hf]
  refine ((abs_add_le _ _).trans (add_le_add (bilinear_bound _ _ _) (bilinear_bound _ _ _))).trans ?_
  linarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ‖B‖*‖sector 0 x‖)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A R : Op E} {t L : ℝ}
theorem bend_norm (ha : ‖A‖ ≤ 2) (hr : ‖R‖ ≤ L) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖bend A R t‖ ≤ 2+4*L := by
  refine (norm_sub_le_of_le (norm_scalar _) (norm_prod (norm_prod ha hr) ha)).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*t)]
  linarith

end
end FixedCayley
