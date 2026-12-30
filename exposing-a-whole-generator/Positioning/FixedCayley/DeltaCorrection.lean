import Positioning.FixedCayley.Delta

/-! Control of the cubic error in the actual Schur correction. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {R S A V D Z B C F J : Op E} {N L v w u α d : ℝ}

theorem AuxScale.cubic (h : AuxScale N L v w) :
    304*N^3*L^4 + (21*N*((w/2)⁻¹*(21*N)*w⁻¹)*(21*N) +
      (75*N^2*L^3*w⁻¹*(21*N) + 10*N*w⁻¹*(75*N^2*L^3))) ≤ w*N^2/8 := by
  have hw := h.wpos
  have hn := h.npos
  have hl := h.lpos
  have h₁ := h.error
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_one₀ hw.le h.small (n := 2))
    (by positivity : 0 ≤ N*L^4)
  have h₃ := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) h.cap)
    (by positivity : 0 ≤ N)
  have h₄ := mul_le_mul_of_nonneg_right (h.small.trans h.cap) (by positivity : 0 ≤ N*L^3)
  field_simp
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ N*L^4 by positivity]

omit [FiniteDimensional ℂ E] in
theorem approximant_error (h : AuxScale N L v w)
    (hz : ‖Z‖ ≤ 21*N) (hb : ‖B‖ ≤ 10*N) (hc : ‖C‖ ≤ w⁻¹)
    (he : ‖F-C‖ ≤ (w/2)⁻¹*(21*N)*w⁻¹)
    (hd : ‖Z-B‖ ≤ 75*N^2*L^3) (hj : ‖Z-B-J‖ ≤ 304*N^3*L^4) :
    ‖Z + Z*F*Z - (B+J+B*C*B)‖ ≤ w*N^2/8 := by
  have hi : Z + Z*F*Z - (B+J+B*C*B) =
      (Z-B-J) + (Z*(F-C)*Z + ((Z-B)*C*Z + B*C*(Z-B))) := by noncomm_ring
  rw [hi]
  exact (norm_add_le_of_le hj (norm_add_le_of_le (norm_prod (norm_prod hz he) hz)
    (norm_add_le_of_le (norm_prod (norm_prod hd hc) hz) (norm_prod (norm_prod hb hc) hd)))).trans
      h.cubic

namespace DeltaData
variable (h : DeltaData A R S V N L u v α d w)
include h

omit [FiniteDimensional ℂ E] in
theorem lower (hD : Lower D w) : Lower (D - deltaOp A R S V u v d) (w/2) := by
  intro x
  have he : ‖deltaOp A R S V u v d‖ ≤ w/2 := h.norm.trans (by
    linarith [h.scale.npos,h.scale.room])
  rw [form_sub]
  linarith [hD x,upper_of_norm he x]

theorem correction_error (hw : Lower D w) :
    ‖correction D (deltaOp A R S V u v d) - approxTerm A R (inverse D) V u v α d‖ ≤
      w*N^2/8 := by
  let Z := deltaOp A R S V u v d
  have hi := hw.unit h.scale.wpos
  have hl : Lower (D-Z) (w/2) := h.lower hw
  have hp := half_pos h.scale.wpos
  have hj := hl.unit hp
  have hc := hw.inv_norm h.scale.wpos
  have hf := hl.inv_norm hp
  have he : ‖inverse (D-Z)-inverse D‖ ≤ (w/2)⁻¹*(21*N)*w⁻¹ := by
    rw [inverse_diff hj hi,sub_sub_cancel]
    exact norm_prod (norm_prod hf h.norm) hc
  rw [correction_expand hj]
  exact approximant_error h.scale h.norm h.first_norm hc he h.linear h.quadratic
end DeltaData

end
end FixedCayley
