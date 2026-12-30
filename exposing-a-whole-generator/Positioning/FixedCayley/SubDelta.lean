import Positioning.FixedCayley.AuxScale
import Mathlib.Tactic.NoncommRing

/-! Second-order expansion of the displaced resolvent. The identity
uses the inverse at the next step only in the error. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {R S U : Op E} {N L α : ℝ}

def resQuadratic (R U : Op E) (α : ℝ) :=
  R*U*(R*U*R) - α • (R*R)

structure ResChange (R S U : Op E) (α N L : ℝ) : Prop where
  old : ‖R‖ ≤ L
  new : ‖S‖ ≤ L
  inc : ‖U‖ ≤ 2*N
  cost : |α| ≤ 2*N^2
  id : S-R = R*(U-α • 1)*S
  small : N ≤ 1
  cap : 1 ≤ L

namespace ResChange
variable (h : ResChange R S U α N L)
include h

theorem n_nonneg : 0 ≤ N := by linarith [(norm_nonneg _).trans h.inc]
theorem l_nonneg : 0 ≤ L := by linarith [h.cap]

theorem term : ‖U-α • (1 : Op E)‖ ≤ 4*N := by
  refine (norm_sub_le_of_le h.inc ((norm_scalar α).trans h.cost)).trans ?_
  nlinarith [h.n_nonneg,h.small]

theorem delta : ‖S-R‖ ≤ 4*N*L^2 := by
  rw [h.id]
  exact (norm_prod (norm_prod h.old h.term) h.new).trans_eq (by ring)

theorem linear_id :
    S-R-R*U*R = R*(U-α • 1)*(S-R) - α • (R*R) := by
  rw [mul_sub (R*_ : Op E) S R,← h.id,mul_sub R U,mul_smul_comm,mul_one,
    sub_mul,smul_mul_assoc]
  abel

theorem linear : ‖S-R-R*U*R‖ ≤ 18*N^2*L^3 := by
  rw [h.linear_id]
  have hs := (norm_scaled (norm_prod h.old h.old) α).trans
    (mul_le_mul_of_nonneg_right h.cost (mul_self_nonneg L))
  refine (norm_sub_le_of_le (norm_prod (norm_prod h.old h.term) h.delta) hs).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.cap (by positivity : 0 ≤ N^2*L^2)]

theorem quadratic_id : S-R-R*U*R-resQuadratic R U α =
    R*(U-α • 1)*(S-R-R*U*R) - α • (R*(R*U*R)) := by
  conv_lhs => rw [h.linear_id]
  rw [resQuadratic,mul_sub (R*_ : Op E) (S-R) (R*U*R),
    mul_sub R U,mul_smul_comm,mul_one,sub_mul _ _ (R*U*R),smul_mul_assoc]
  abel

theorem quadratic : ‖S-R-R*U*R-resQuadratic R U α‖ ≤ 76*N^3*L^4 := by
  rw [h.quadratic_id]
  have hn := h.n_nonneg
  have hl := h.l_nonneg
  have hs := (norm_scaled (norm_prod h.old (norm_prod (norm_prod h.old h.inc) h.old)) α).trans
    (mul_le_mul_of_nonneg_right h.cost (by positivity))
  refine (norm_sub_le_of_le (norm_prod (norm_prod h.old h.term) h.linear) hs).trans ?_
  linarith [mul_le_mul_of_nonneg_right h.cap (by positivity : 0 ≤ N^3*L^3)]

end ResChange

end
end FixedCayley
