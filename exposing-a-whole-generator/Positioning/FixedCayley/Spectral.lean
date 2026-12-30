import Positioning.FixedCayley.Trace

/-! Spectral projection and the exact count with strict lower endpoint. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A : Op E} (hA : IsSelfAdjoint A) (b : ℝ)

def high : Submodule ℂ E :=
  Submodule.span ℂ (Set.range (fun i : {j // b < eigenVal hA j} => eigenBasis hA i.val))

def cut : Op E := diag (eigenBasis hA) fun i => if b < eigenVal hA i then 1 else 0

theorem cut_sa : IsSelfAdjoint (cut hA b) := diag_sa _ _

theorem cut_sq : cut hA b * cut hA b = cut hA b := by
  rw [cut,diag_mul]
  congr 1
  funext i
  split <;> simp

theorem cut_norm : ‖cut hA b‖ ≤ 1 := by
  apply diag_norm _ _ zero_le_one
  intro i
  split <;> simp

theorem cut_contract (x : E) : ‖cut hA b x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (cut hA b).le_of_opNorm_le (cut_norm hA b) x

theorem cut_mem (x : E) : cut hA b x ∈ high hA b := by
  rw [cut,diag_apply]
  apply Submodule.sum_mem
  intro i _
  split
  next hi => exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
  next => simp

theorem high_on {x : E} (hx : x ∈ high hA b) : cut hA b x = x := by
  have he : high hA b ≤ LinearMap.ker ((cut hA b).toLinearMap - LinearMap.id) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change cut hA b (eigenBasis hA i.val) - eigenBasis hA i.val = 0
    rw [cut,diag_on,ite_eq_left i.property,one_smul,sub_self]
  exact sub_eq_zero.mp (show cut hA b x - x = 0 from he hx)

theorem low_coeff {x : E} (hx : x ∈ (high hA b)ᗮ) {i : Dim E}
    (hi : b < eigenVal hA i) : ⟪eigenBasis hA i,x⟫_ℂ = 0 :=
  ((high hA b).mem_orthogonal _).mp hx _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)

theorem high_coeff {x : E} (hx : x ∈ high hA b) {i : Dim E}
    (hi : ¬b < eigenVal hA i) : ⟪eigenBasis hA i,x⟫_ℂ = 0 := by
  have he := diag_coeff (eigenBasis hA) (fun j => if b < eigenVal hA j then 1 else 0) x i
  change ⟪eigenBasis hA i,cut hA b x⟫_ℂ = _ at he
  simpa only [high_on hA b hx, ite_eq_right hi, Complex.ofReal_zero, zero_mul] using he

theorem form_spectral (x : E) :
    form A x = ∑ i, eigenVal hA i * ‖⟪eigenBasis hA i,x⟫_ℂ‖^2 :=
  (congrArg (fun T => form T x) (eigen_diag hA)).symm.trans (diag_form _ _ _)

theorem high_above : Above A b (high hA b) := by
  intro x hx hn
  rw [form_spectral hA, ← (eigenBasis hA).sum_sq_norm_inner_right x, mul_sum]
  apply sum_lt_sum
  · intro i _
    by_cases hi : b < eigenVal hA i
    · exact mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)
    · simp [high_coeff hA b hx hi]
  · have hpos : (∑ i, ‖⟪eigenBasis hA i,x⟫_ℂ‖^2) ≠ 0 := by
      rw [OrthonormalBasis.sum_sq_norm_inner_right]
      positivity
    obtain ⟨i,hi,hu⟩ := exists_ne_zero_of_sum_ne_zero hpos
    have hg : b < eigenVal hA i := by
      by_contra ht
      exact hu (by simp [high_coeff hA b hx ht])
    exact ⟨i,hi,mul_lt_mul_of_pos_right hg (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hu))⟩

theorem low_below {x : E} (hx : x ∈ (high hA b)ᗮ) : form A x ≤ b * ‖x‖^2 := by
  rw [form_spectral hA, ← (eigenBasis hA).sum_sq_norm_inner_right x, mul_sum]
  apply sum_le_sum
  intro i _
  by_cases hi : b < eigenVal hA i
  · simp [low_coeff hA b hx hi]
  · exact mul_le_mul_of_nonneg_right (not_lt.mp hi) (sq_nonneg _)

theorem high_dim : finrank ℂ (high hA b) = countAbove A b := by
  refine le_antisymm (above_dim (high_above hA b)) (countAbove_le ?_)
  intro S hs
  exact dim_of_disjoint (Submodule.disjoint_def.mpr fun x hx hl =>
    by_contra fun hn => (low_below hA b hl).not_gt (hs x hx hn))

theorem countAbove_eigen :
    countAbove A b = (univ.filter fun i => b < eigenVal hA i).card := by
  let f : {j // b < eigenVal hA j} → Dim E := Subtype.val
  have h := (eigenBasis hA).orthonormal.comp f Subtype.val_injective
  rw [← high_dim hA]
  exact (finrank_span_eq_card h.linearIndependent).trans (Fintype.card_subtype _)

theorem cut_trace : tr (cut hA b) = (countAbove A b : ℂ) := by
  rw [cut,tr_diag,Finset.sum_boole,countAbove_eigen hA]
  norm_cast

theorem cut_hs : hs2 (cut hA b) = countAbove A b := by
  rw [hs2, (cut_sa hA b).star_eq, cut_sq,cut_trace,Complex.natCast_re]

theorem cut_form (x : E) : form (cut hA b) x = ‖cut hA b x‖^2 := by
  have he := inner_star (cut hA b) x (cut hA b x)
  rw [(cut_sa hA b).star_eq, ← mul_apply_eq_comp,cut_sq] at he
  rw [form,ContinuousLinearMap.reApplyInnerSelf_apply,← inner_conj_symm,he,
    RCLike.conj_re,inner_self_eq_norm_sq]

end
end FixedCayley
