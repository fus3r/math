import Positioning.FixedCayley.SubDelta
import Positioning.FixedCayley.SecondOrder

/-! The exact change Z of the auxiliary operator after subtracting the
change in its deterministic edge. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {R S A V : Op E} {N L v w u α d : ℝ}

def deltaOp (A R S V : Op E) (u v d : ℝ) :=
  u • V - v • (A*(S-R)*A) - d • (1 : Op E)

theorem first_res (A R V : Op E) (u v : ℝ) :
    firstTerm A R V u v = u • V - v • (A*(R*(u • V)*R)*A) := by
  simp only [firstTerm,smul_sub,mul_smul_comm,smul_mul_assoc,mul_assoc]
  module

theorem second_res (A R V : Op E) (u v α d : ℝ) :
    secondTerm A R V u v α d =
      -(v • (A*resQuadratic R (u • V) α*A)) - d • (1 : Op E) := by
  simp only [secondTerm,resQuadratic,mul_sub,sub_mul,smul_sub,mul_smul_comm,
    smul_mul_assoc,mul_assoc]
  module

theorem delta_first (A R S V : Op E) (u v d : ℝ) :
    deltaOp A R S V u v d - firstTerm A R V u v =
      -(v • (A*(S-R-R*(u • V)*R)*A)) - d • (1 : Op E) := by
  rw [deltaOp,first_res,mul_sub A (S-R),sub_mul,smul_sub]
  abel

theorem delta_second (A R S V : Op E) (u v α d : ℝ) :
    deltaOp A R S V u v d - firstTerm A R V u v - secondTerm A R V u v α d =
      -(v • (A*(S-R-R*(u • V)*R-resQuadratic R (u • V) α)*A)) := by
  rw [delta_first,second_res,mul_sub A _ (resQuadratic _ _ _),sub_mul,smul_sub]
  abel

structure DeltaData (A R S V : Op E) (N L u v α d w : ℝ) : Prop where
  scale : AuxScale N L v w
  size : |u| ≤ N
  letter : ‖V‖ ≤ 2
  special : ‖A‖ ≤ 2
  drift : |d| ≤ 3*N^2
  change : ResChange R S (u • V) α N L

namespace DeltaData
variable (h : DeltaData A R S V N L u v α d w)
include h

theorem first_norm : ‖firstTerm A R V u v‖ ≤ 10*N := by
  have hn := h.scale.npos
  have hs := norm_prod h.special (norm_prod (norm_prod h.change.old h.change.inc) h.change.old)
  rw [first_res]
  have hh := norm_scaled (norm_prod hs h.special) v
  rw [abs_of_pos h.scale.vpos] at hh
  refine (norm_sub_le_of_le h.change.inc hh).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.scale.contraction hn.le]

theorem norm : ‖deltaOp A R S V u v d‖ ≤ 21*N := by
  have hn := h.scale.npos
  have hh := norm_scaled (norm_prod (norm_prod h.special h.change.delta) h.special) v
  rw [abs_of_pos h.scale.vpos] at hh
  refine (norm_sub_le_of_le (norm_sub_le_of_le h.change.inc hh) ((norm_scalar _).trans h.drift)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.scale.contraction hn.le,
    mul_le_mul_of_nonneg_left h.scale.nsmall hn.le]

theorem linear : ‖deltaOp A R S V u v d - firstTerm A R V u v‖ ≤ 75*N^2*L^3 := by
  have hp := h.scale.lpos
  have hh := norm_scaled (norm_prod (norm_prod h.special h.change.linear) h.special) v
  rw [abs_of_pos h.scale.vpos] at hh
  rw [delta_first]
  refine (norm_sub_le_of_le ((norm_neg _).le.trans hh) ((norm_scalar _).trans h.drift)).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.scale.vsmall (by positivity : 0 ≤ N^2*L^3),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 3) h.scale.cap) (sq_nonneg N)]

theorem quadratic :
    ‖deltaOp A R S V u v d - firstTerm A R V u v - secondTerm A R V u v α d‖ ≤ 304*N^3*L^4 := by
  rw [delta_second,norm_neg]
  have hh := norm_scaled (norm_prod (norm_prod h.special h.change.quadratic) h.special) v
  rw [abs_of_pos h.scale.vpos] at hh
  have hn := h.scale.npos
  linarith [mul_le_mul_of_nonneg_right h.scale.vsmall (by positivity : 0 ≤ N^3*L^4)]

end DeltaData

end
end FixedCayley
