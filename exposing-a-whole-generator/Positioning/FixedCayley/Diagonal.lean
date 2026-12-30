import Positioning.FixedCayley.Walk

/-! Spectral calculus used for the finite blocks. An explicit real
diagonal in a complex orthonormal basis keeps the cutoff convention
visible even at an eigenvalue. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module InnerProductSpace
open scoped InnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]

def Lower (A : Op E) (b : ℝ) : Prop := ∀ x, b * ‖x‖^2 ≤ form A x

theorem Lower.mono {A : Op E} {s t : ℝ} (h : Lower A t) (hst : s ≤ t) : Lower A s :=
  fun x => (mul_le_mul_of_nonneg_right hst (sq_nonneg _)).trans (h x)

theorem op_ext (e : OrthonormalBasis I ℂ E) {A B : Op E} (h : ∀ i, A (e i) = B (e i)) :
    A = B := by
  apply ContinuousLinearMap.coe_injective
  apply e.toBasis.ext
  rw [OrthonormalBasis.coe_toBasis]
  exact h

def diag (e : OrthonormalBasis I ℂ E) (f : I → ℝ) : Op E :=
  ∑ i, f i • rankOne ℂ (e i) (e i)

variable (e : OrthonormalBasis I ℂ E) (f g : I → ℝ)

theorem diag_apply (x : E) :
    diag e f x = ∑ i, ((f i : ℂ) * ⟪e i, x⟫_ℂ) • e i := by
  simp only [diag, _root_.sum_apply, smul_apply, rankOne_apply, mul_smul, Complex.coe_smul]

@[simp] theorem diag_on (i : I) : diag e f (e i) = f i • e i := by
  classical
  rw [diag_apply, sum_eq_single i]
  · rw [orthonormal_iff_ite.mp e.orthonormal i i, ite_eq_left rfl, mul_one, Complex.coe_smul]
  · intro j _ hj
    rw [e.orthonormal.inner_eq_zero hj, mul_zero, zero_smul]
  · simp

theorem diag_coeff (x : E) (i : I) :
    ⟪e i,diag e f x⟫_ℂ = (f i : ℂ) * ⟪e i,x⟫_ℂ := by
  rw [diag_apply]
  exact e.orthonormal.inner_right_fintype _ _

theorem diag_form (x : E) :
    form (diag e f) x = ∑ i, f i * ‖⟪e i,x⟫_ℂ‖^2 := by
  rw [form, ContinuousLinearMap.reApplyInnerSelf_apply, ← e.sum_inner_mul_inner, map_sum]
  apply sum_congr rfl
  intro i _
  rw [← inner_conj_symm, diag_coeff, map_mul (starRingEnd ℂ), Complex.conj_ofReal, mul_assoc,
    RCLike.conj_mul, ← RCLike.ofReal_pow]
  exact (Complex.re_ofReal_mul _ _).trans (congrArg (f i * ·) (Complex.ofReal_re _))

theorem diag_norm_sq (x : E) :
    ‖diag e f x‖ ^ 2 = ∑ i, (f i)^2 * ‖⟪e i,x⟫_ℂ‖^2 := by
  rw [← e.sum_sq_norm_inner_right (diag e f x)]
  simp only [diag_coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem diag_upper {b : ℝ} (h : ∀ i, f i ≤ b) : Upper (diag e f) b := by
  intro x
  rw [diag_form, ← e.sum_sq_norm_inner_right, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem diag_lower {b : ℝ} (h : ∀ i, b ≤ f i) : Lower (diag e f) b := by
  intro x
  rw [diag_form, ← e.sum_sq_norm_inner_right, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem diag_norm {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, |f i| ≤ b) : ‖diag e f‖ ≤ b := by
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb (norm_nonneg _))).mp
  rw [diag_norm_sq, mul_pow, ← e.sum_sq_norm_inner_right, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (sq_le_sq.mpr ((h i).trans (le_abs_self _)))

theorem diag_mono (h : ∀ i, f i ≤ g i) (x : E) :
    form (diag e f) x ≤ form (diag e g) x := by
  rw [diag_form,diag_form]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

theorem diag_mul : diag e f * diag e g = diag e (fun i => f i * g i) := by
  apply op_ext e
  intro i
  simp only [mul_apply_eq_comp, diag_on, ContinuousLinearMap.map_smul_of_tower, smul_smul, mul_comm]

theorem diag_add : diag e f + diag e g = diag e (fun i => f i + g i) := by
  apply op_ext e
  intro i
  simp only [add_apply, diag_on, add_smul]

theorem diag_sub : diag e f - diag e g = diag e (fun i => f i - g i) := by
  apply op_ext e
  intro i
  simp only [sub_apply, diag_on, sub_smul]

theorem diag_smul (a : ℝ) : a • diag e f = diag e (fun i => a * f i) := by
  apply op_ext e
  intro i
  simp only [smul_apply, diag_on, smul_smul]

theorem diag_const (a : ℝ) : diag e (fun _ => a) = a • (1 : Op E) := by
  apply op_ext e
  intro i
  rw [diag_on,smul_apply]
  rfl

@[simp] theorem diag_one : diag e (fun _ => 1) = 1 := by rw [diag_const,one_smul]

theorem diag_pow (n : ℕ) : diag e f ^ n = diag e (fun i => (f i)^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, diag_mul]; simp only [pow_succ]

variable [FiniteDimensional ℂ E]
theorem diag_sa : IsSelfAdjoint (diag e f) := by
  simp only [isSelfAdjoint_iff, diag, star_sum, star_smul, star_trivial,
    ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]

abbrev Dim (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Fin (finrank ℂ E)

variable {A : Op E} (hA : IsSelfAdjoint A)
def eigenBasis := hA.isSymmetric.eigenvectorBasis (show finrank ℂ E = finrank ℂ E from rfl)
def eigenVal := hA.isSymmetric.eigenvalues (show finrank ℂ E = finrank ℂ E from rfl)

theorem eigen_apply (i : Dim E) :
    A (eigenBasis hA i) = eigenVal hA i • eigenBasis hA i := by
  rw [← Complex.coe_smul]
  exact hA.isSymmetric.apply_eigenvectorBasis rfl i

theorem eigen_diag : diag (eigenBasis hA) (eigenVal hA) = A :=
  op_ext _ fun i => (diag_on _ _ _).trans (eigen_apply hA i).symm

theorem eigen_form (i : Dim E) : form A (eigenBasis hA i) = eigenVal hA i := by
  rw [form, ContinuousLinearMap.reApplyInnerSelf_apply, eigen_apply hA,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  change ((eigenVal hA i : ℂ) * _).re = _
  rw [Complex.re_ofReal_mul]
  change _ * RCLike.re ⟪eigenBasis hA i, eigenBasis hA i⟫_ℂ = _
  rw [inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one, one_pow, mul_one]

theorem eigen_le {b : ℝ} (h : Upper A b) (i : Dim E) : eigenVal hA i ≤ b := by
  have he := h (eigenBasis hA i)
  rwa [eigen_form hA, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at he

theorem eigen_ge {b : ℝ} (h : Lower A b) (i : Dim E) : b ≤ eigenVal hA i := by
  have he := h (eigenBasis hA i)
  rwa [eigen_form hA, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at he

theorem eigen_abs (i : Dim E) : |eigenVal hA i| ≤ ‖A‖ := by
  have he := form_bound A (eigenBasis hA i)
  rwa [eigen_form hA, OrthonormalBasis.norm_eq_one, one_pow, mul_one] at he

end
end FixedCayley
