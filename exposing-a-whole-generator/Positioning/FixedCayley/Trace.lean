import Positioning.FixedCayley.Diagonal

/-! Unnormalized trace and squared Hilbert-Schmidt norm in a block. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]

def tr (A : Op E) : ℂ := LinearMap.trace ℂ E A.toLinearMap

theorem tr_basis (A : Op E) (e : OrthonormalBasis I ℂ E) :
    tr A = ∑ i, ⟪e i,A (e i)⟫_ℂ := by
  classical
  rw [tr,LinearMap.trace_eq_matrix_trace _ e.toBasis,Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
    ← Basis.equivFun_apply,OrthonormalBasis.coe_toBasis_repr]
  exact e.repr_apply_apply (A (e i)) i

theorem tr_form (A : Op E) (e : OrthonormalBasis I ℂ E) :
    (tr A).re = ∑ i, form A (e i) := by
  rw [tr_basis A e, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [← inner_conj_symm, Complex.conj_re]
  rfl

theorem tr_diag (e : OrthonormalBasis I ℂ E) (f : I → ℝ) :
    tr (diag e f) = ↑(∑ i, f i) := by
  rw [tr_basis _ e,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [diag_on, ← Complex.coe_smul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, e.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one]

@[simp] theorem tr_zero : tr (0 : Op E) = 0 := by
  change LinearMap.trace ℂ E 0 = _
  rw [map_zero]

@[simp] theorem tr_add (A B : Op E) : tr (A+B) = tr A + tr B := by
  simp only [tr,ContinuousLinearMap.toLinearMap_add,map_add]

@[simp] theorem tr_sub (A B : Op E) : tr (A-B) = tr A - tr B := by
  simp only [tr,ContinuousLinearMap.toLinearMap_sub,map_sub]

@[simp] theorem tr_smul (c : ℂ) (A : Op E) : tr (c • A) = c * tr A := by
  simp only [tr,ContinuousLinearMap.toLinearMap_smul,map_smul,smul_eq_mul]

@[simp] theorem tr_rsmul (c : ℝ) (A : Op E) : tr (c • A) = c * tr A :=
  by rw [← Complex.coe_smul, tr_smul]

theorem tr_sum {J : Type} (s : Finset J) (f : J → Op E) :
    tr (∑ i ∈ s, f i) = ∑ i ∈ s, tr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, tr_add, ih]

theorem tr_mul (A B : Op E) : tr (A * B) = tr (B * A) := by
  simp only [tr,ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm _ _ _

theorem tr_cycle (A B C : Op E) : tr (A * B * C) = tr (C * A * B) := by
  rw [tr_mul, mul_assoc]

variable [FiniteDimensional ℂ E]

@[simp] theorem tr_one : tr (1 : Op E) = finrank ℂ E := LinearMap.trace_one ℂ E

theorem tr_norm_le (A : Op E) : ‖tr A‖ ≤ (finrank ℂ E : ℝ) * ‖A‖ := by
  let e := stdOrthonormalBasis ℂ E
  rw [tr_basis A e]
  refine (norm_sum_le _ _).trans ?_
  have h (i : Dim E) : ‖⟪e i,A (e i)⟫_ℂ‖ ≤ ‖A‖ := by
    refine (norm_inner_le_norm _ _).trans ?_
    simpa only [e.norm_eq_one, one_mul, mul_one] using
      mul_le_mul_of_nonneg_left (A.le_opNorm (e i)) (norm_nonneg (e i))
  simpa only [card_univ, Dim, Fintype.card_fin,nsmul_eq_mul] using
    sum_le_card_nsmul univ _ _ (fun i _ => h i)

theorem star_inner (A : Op E) (x y : E) : ⟪star A x,y⟫_ℂ = ⟪x,A y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

theorem inner_star (A : Op E) (x y : E) : ⟪x,star A y⟫_ℂ = ⟪A x,y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]

theorem tr_star (A : Op E) : tr (star A) = star (tr A) := by
  let e := stdOrthonormalBasis ℂ E
  rw [tr_basis _ e,tr_basis A e,star_sum]
  exact sum_congr rfl fun i _ => (inner_star _ _ _).trans (inner_conj_symm _ _).symm

def hs2 (A : Op E) : ℝ := (tr (star A * A)).re

theorem hs2_basis (A : Op E) (e : OrthonormalBasis I ℂ E) :
    hs2 A = ∑ i, ‖A (e i)‖^2 := by
  rw [hs2,tr_basis _ e,Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_apply_eq_comp,inner_star]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (A (e i))

theorem hs2_nonneg (A : Op E) : 0 ≤ hs2 A := by
  rw [hs2_basis A (stdOrthonormalBasis ℂ E)]
  exact sum_nonneg fun _ _ => sq_nonneg _

@[simp] theorem hs2_star (A : Op E) : hs2 (star A) = hs2 A := by
  rw [hs2,star_star,tr_mul]; rfl

theorem hs2_ortho (A : Op E) {v : I → E} (hv : Orthonormal ℂ v) :
    ∑ i, ‖A (v i)‖^2 ≤ hs2 A := by
  let e := stdOrthonormalBasis ℂ E
  rw [← hs2_star, hs2_basis _ e]
  simp only [← e.sum_sq_norm_inner_right (A _)]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have h := hv.sum_inner_products_le (s := univ) (star A (e i))
  simp only [inner_star] at h
  exact le_trans (sum_le_sum fun j _ => (congrArg (· ^ 2)
    (norm_inner_symm (𝕜 := ℂ) (e i) (A (v j)))).le) h

end
end FixedCayley
