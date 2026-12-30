import Positioning.FixedCayley.Resolvent

/-! Quadratic-form identities for the variational Schur comparison. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def pair (x y : E) : ℝ := RCLike.re ⟪x,y⟫_ℂ

theorem pair_comm (x y : E) : pair x y = pair y x := by
  rw [pair,pair,← inner_conj_symm,RCLike.conj_re]

theorem pair_le (x y : E) : pair x y ≤ ‖x‖ * ‖y‖ :=
  (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem abs_pair_le (x y : E) : |pair x y| ≤ ‖x‖ * ‖y‖ :=
  (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

@[simp] theorem pair_self (x : E) : pair x x = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

@[simp] theorem pair_add_left (x y z : E) : pair (x+y) z = pair x z + pair y z := by
  simp only [pair,inner_add_left,map_add]

@[simp] theorem pair_add_right (x y z : E) : pair x (y+z) = pair x y + pair x z := by
  simp only [pair,inner_add_right,map_add]

@[simp] theorem pair_sub_left (x y z : E) : pair (x-y) z = pair x z - pair y z := by
  simp only [pair,inner_sub_left,map_sub]

@[simp] theorem pair_sub_right (x y z : E) : pair x (y-z) = pair x y - pair x z := by
  simp only [pair,inner_sub_right,map_sub]

@[simp] theorem pair_smul_left (r : ℝ) (x y : E) : pair (r • x) y = r * pair x y := by
  rw [pair, pair, ← Complex.coe_smul, inner_smul_left,Complex.conj_ofReal]
  exact Complex.re_ofReal_mul _ _

@[simp] theorem pair_smul_right (r : ℝ) (x y : E) : pair x (r • y) = r * pair x y := by
  rw [pair_comm, pair_smul_left,pair_comm]

theorem form_pair (A : Op E) (x : E) : form A x = pair (A x) x := rfl

theorem form_rsmul (A : Op E) (r : ℝ) (x : E) : form A (r • x) = r^2 * form A x := by
  rw [← Complex.coe_smul,form_vector_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem norm_add_pair (x y : E) : ‖x+y‖^2 = ‖x‖^2 + 2 * pair x y + ‖y‖^2 :=
  norm_add_sq (𝕜 := ℂ) _ _

theorem bilinear_bound (A : Op E) (x y : E) :
    |pair (A x) y| ≤ ‖A‖ * ‖x‖ * ‖y‖ :=
  (abs_pair_le _ _).trans (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))

variable [FiniteDimensional ℂ E] {A : Op E}

theorem pair_sa (h : IsSelfAdjoint A) (x y : E) : pair (A x) y = pair x (A y) :=
  congrArg RCLike.re (h.isSymmetric x y)

theorem pair_flip (h : IsSelfAdjoint A) (x y : E) : pair (A x) y = pair (A y) x :=
  (pair_sa h x y).trans (pair_comm _ _)

theorem form_sandwich (h : IsSelfAdjoint A) (B : Op E) (x : E) :
    form (A * B * A) x = form B (A x) := by
  rw [form_pair, mul_apply_eq_comp,mul_apply_eq_comp,pair_sa h]; rfl

theorem form_plus (h : IsSelfAdjoint A) (x y : E) :
    form A (x+y) = form A x + 2 * pair (A x) y + form A y := by
  simp only [form_pair,map_add,pair_add_left,pair_add_right]
  rw [pair_flip h y x]; ring

theorem form_minus (h : IsSelfAdjoint A) (x y : E) :
    form A (x-y) = form A x - 2 * pair (A x) y + form A y := by
  simp only [form_pair,map_sub,pair_sub_left,pair_sub_right]
  rw [pair_flip h y x]; ring

theorem lower_cross (h : IsSelfAdjoint A) (h₀ : Lower A 0) (x y : E) :
    2 * pair (A x) y ≤ form A x + form A y := by
  have hh := h₀ (x-y)
  rw [form_minus h,zero_mul] at hh
  linarith

theorem inverse_test (h : IsSelfAdjoint A) (h₀ : Lower A 0) (hu : IsUnit A) (x y : E) :
    2 * pair y x ≤ form A x + form (inverse A) y := by
  have hh := lower_cross h h₀ (inverse A y) x
  rw [unit_apply_inverse hu,form_pair,unit_apply_inverse hu,pair_comm y (inverse A y)] at hh
  rw [add_comm]
  exact hh

theorem sa_sandwich (h : IsSelfAdjoint A) {B : Op E} (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (A * B * A) := by
  rw [isSelfAdjoint_iff, star_mul, star_mul,h.star_eq,hb.star_eq,mul_assoc]

end
end FixedCayley
