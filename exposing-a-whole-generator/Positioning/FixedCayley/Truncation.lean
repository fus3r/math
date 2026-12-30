import Positioning.FixedCayley.AuxWalk

/-! Simultaneous geometric truncation of the resolvent. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {H : Op E}
    {n : ℕ} {a z q L : ℝ} {X : FieldOp n} {F : TreeOp}

def truncation {M : Type} [Zero M] [One M] [Add M] [Mul M] [SMul ℝ M]
    (H : M) (z : ℝ) : ℕ → M
  | 0 => 0
  | j+1 => z⁻¹ • (1 + H * truncation H z j)

theorem truncation_apply (X : FieldOp n) (z : ℝ) (j : ℕ) (t : Draw n) (i : Index t.1) :
    truncation X z j t i = truncation (X t i) z j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [truncation, Pi.smul_apply, Pi.add_apply, Pi.one_apply, Pi.mul_apply,ih]

theorem truncation_sa [CompleteSpace E] (h : IsSelfAdjoint H) (z : ℝ) (j : ℕ) :
    IsSelfAdjoint (truncation H z j) ∧ Commute H (truncation H z j) := by
  induction j with
  | zero => exact ⟨.zero _,.zero_right _⟩
  | succ j ih =>
    rw [truncation]
    refine ⟨real_adj ((IsSelfAdjoint.one _).add ?_) _,
      ((Commute.one_right _).add_right ((Commute.refl _).mul_right ih.2)).smul_right _⟩
    rw [IsSelfAdjoint,star_mul,ih.1,h,ih.2.eq]

theorem Expansion.truncation (h : Expansion 1 a X F) (hz : 1 ≤ z) (j : ℕ) :
    Expansion j ((1+a)^j) (truncation X z j) (truncation F z j) := by
  have ha := h.nonneg
  have hz' : 0 < z := by linarith
  induction j with
  | zero => exact (.mono (.zero _) le_rfl (by simp))
  | succ j ih =>
    rw [FixedCayley.truncation,FixedCayley.truncation]
    refine (((Expansion.one _ _).add (h.mul ih)).smul _).mono (by omega) ?_
    have he := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hz)
      (by positivity : 0 ≤ 1+a*(1+a)^j)
    rw [abs_of_pos (inv_pos.mpr hz'),pow_succ]
    linarith [one_le_pow₀ (n := j) (by linarith : 1 ≤ 1+a)]

theorem sub_res_eq (hh : IsUnit (gap z H)) (hz : 0 < z) :
    z⁻¹ • (1 + H * inverse (gap z H)) = inverse (gap z H) := by
  have he := mul_inverse_cancel _ hh
  conv_lhs at he => lhs;rw [gap]
  rw [sub_mul,smul_mul_assoc,one_mul] at he
  rw [← sub_eq_iff_eq_add.mp he,inv_smul_smul₀ hz.ne']

theorem truncation_error (hh : IsUnit (gap z H)) (hz : 0 < z)
    (hq : z⁻¹*‖H‖ ≤ q) (hl : ‖inverse (gap z H)‖ ≤ L) (j : ℕ) :
    ‖inverse (gap z H) - truncation H z j‖ ≤ q^j*L := by
  have hp := (mul_nonneg (inv_nonneg.mpr hz.le) (norm_nonneg _)).trans hq
  have hl' := (norm_nonneg _).trans hl
  induction j with
  | zero => simpa [truncation] using hl
  | succ j ih =>
    rw [truncation]
    conv_lhs => arg 1; lhs; rw [← sub_res_eq hh hz]
    rw [← smul_sub,add_sub_add_left_eq_sub,← mul_sub]
    refine (norm_scaled (norm_prod (le_refl ‖H‖) ih) _).trans ?_
    rw [abs_of_pos (inv_pos.mpr hz),← mul_assoc,pow_succ']
    exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_eq (by ring)

end
end FixedCayley
