import Positioning.Cutoff.Root

/-! Spectral separation for a real self-adjoint contraction. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B S : E →L[ℝ] E} {c : ℝ}

theorem comm_eval (h : Commute A B) (x : E) : A (B x) = B (A x) :=
  DFunLike.congr_fun h.eq x

theorem signs [CompleteSpace E] (h : SymmetricOp A) (ha : ‖A‖ ≤ 1) (hs : Commute S A) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ (∀ x ∈ M, S x ∈ M) ∧
      (∀ x ∈ M, 0 ≤ ⟪A x,x⟫) ∧ (∀ x ∈ Mᗮ, ⟪A x,x⟫ ≤ 0) := by
  obtain ⟨R,_,hp,hr,hc⟩ := root h ha
  let M := LinearMap.ker (R-A).toLinearMap
  have he (x : E) : x ∈ M ↔ R x = A x := sub_eq_zero.trans Iff.rfl
  have hh (x : E) : R x + A x ∈ M := by
    have hu : R (R x) = A (A x) := DFunLike.congr_fun hr x
    rw [he,map_add,map_add,hu,comm_eval (hc A (Commute.refl _)).symm]
    exact add_comm _ _
  refine ⟨M,(R-A).isClosed_ker,?_,?_,?_⟩
  · intro x hx
    rw [he,comm_eval (hc S hs).symm,comm_eval hs.symm,(he x).mp hx]
  · intro x hx
    rw [← (he x).mp hx]
    exact hp x
  · intro x hx
    have hu := (Submodule.mem_orthogonal M _).mp hx _ (hh x)
    rw [inner_add_left] at hu
    linarith [hp x]

def gap (S : E →L[ℝ] E) (c : ℝ) := S*S - (c^2) • (1 : E →L[ℝ] E)

theorem gap_apply (x : E) : gap S c x = S (S x) - c^2 • x := rfl

theorem gap_form (h : SymmetricOp S) (x : E) : ⟪gap S c x,x⟫ = ‖S x‖^2 - (c*‖x‖)^2 := by
  rw [gap_apply,inner_sub_left,h,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,mul_pow]

theorem gap_bound (h : SymmetricOp S) (hs : ∀ x, ‖S x‖ ≤ ‖x‖) (hc : 0 ≤ c) (hu : c ≤ 1) :
    ‖gap S c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hs x) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (hs (S x)) 2
  have h₃ : c^2 ≤ 1 := by nlinarith
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),gap_apply,norm_sub_sq_real,
    real_inner_smul_right,h,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg c),mul_pow]
  nlinarith only [h₂,mul_nonneg (sq_nonneg c) (sq_nonneg ‖S x‖),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_right (show (c^2)^2 ≤ c^2 by nlinarith [sq_nonneg c]) (sq_nonneg ‖x‖)]

theorem split [CompleteSpace E] (h : SymmetricOp S) (hs : ∀ x, ‖S x‖ ≤ ‖x‖)
    (hc : 0 ≤ c) (hu : c ≤ 1) :
    ∃ M : Submodule ℝ E, IsClosed (M : Set E) ∧ (∀ x ∈ M, S x ∈ M) ∧
      (∀ x ∈ M, c*‖x‖ ≤ ‖S x‖) ∧ (∀ x ∈ Mᗮ, ‖S x‖ ≤ c*‖x‖) := by
  have he : SymmetricOp (gap S c) := by
    intro x y
    rw [gap_apply,gap_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,h,h]
  have hh : Commute S (gap S c) :=
    ((Commute.refl _).mul_right (Commute.refl _)).sub_right ((Commute.one_right _).smul_right _)
  obtain ⟨M,hm,hi,h₁,h₂⟩ := signs he (gap_bound h hs hc hu) hh
  refine ⟨M,hm,hi,fun x hx => ?_,fun x hx => ?_⟩
  · have hh' := h₁ x hx
    rwa [gap_form h,sub_nonneg,sq_le_sq₀ (by positivity) (norm_nonneg _)] at hh'
  · have hh' := h₂ x hx
    rwa [gap_form h,sub_nonpos,sq_le_sq₀ (norm_nonneg _) (by positivity)] at hh'

end
end Multiplicity.Cutoff

