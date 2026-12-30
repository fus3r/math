import Positioning.FixedCayley.Rays

/-! Exact centering of a new pair of letters. Multiplying the geometric
series by the scalar resolvent denominator leaves just the two first
powers and the scalar edge correction. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {a b g r : ℝ} {U V A W : Op E}

def insertOp (A : Op E) (g a : ℝ) : Op E := a • A - beta a g • (1 : Op E)
def starter (W : Op E) (g : ℝ) := inverse (1-g • W)*W

theorem insert_norm (hA : ‖A‖ ≤ 2) (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8) :
    ‖insertOp A g a‖ ≤ 1/2 := by
  have hb : |beta a g| ≤ 2*a^2 := by
    rw [abs_of_nonneg (beta_nonneg hg a)]
    exact (beta_le_increment hg hg' a).trans (increment_le _)
  refine (norm_sub_le_of_le (norm_scaled hA a) ((norm_scalar _).trans hb)).trans ?_
  nlinarith [sq_abs a,abs_nonneg a]

theorem insert_lip (hA : ‖A‖ ≤ 2) (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8) :
    ‖insertOp A g a - insertOp A g b‖ ≤ 3*|a-b| := by
  rw [insertOp,insertOp,sub_sub_sub_comm,← sub_smul,← sub_smul]
  exact (norm_sub_le_of_le (norm_scaled hA _)
    ((norm_scalar _).trans (beta_lipschitz hg hg' ha hb))).trans_eq (by ring)

theorem green_scale (hg : 0 ≤ g) (hg' : g ≤ 1) (hW : ‖W‖ ≤ 1/2) : ‖g • W‖ ≤ 1/2 := by
  apply (norm_scaled hW _).trans
  rw [abs_of_nonneg hg]
  linarith

theorem ratio_scale (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8) : |ratio (g*a)| ≤ 1/2 := by
  apply (ratio_abs _).trans
  rw [abs_mul,abs_of_nonneg hg]
  exact (mul_le_of_le_one_left (abs_nonneg _) hg').trans (ha.trans (by norm_num))

theorem poisson_factor (U V : Op E) (a g : ℝ) :
    (1-ratio (g*a)^2) • (1-g • insertOp (U+V) g a) =
      (1+ratio (g*a)^2) • (1 : Op E) - ratio (g*a) • (U+V) := by
  let r := ratio (g*a)
  have he : (1-r^2)*g*a = r := by rw [mul_assoc,mul_comm]; exact ratio_eq _
  have hf : (1-r^2)*g*beta a g = 2*r^2 := by
    change (1-r^2)*g*(2*a*r) = _
    rw [show (1-r^2)*g*(2*a*r) = 2*((1-r^2)*g*a)*r by ring,he]
    ring
  unfold insertOp
  rw [smul_sub,smul_smul,smul_sub,smul_smul,smul_smul,he,hf]
  change (1-r^2) • (1 : Op E) - (r • (U+V) - (2*r^2) • 1) =
    (1+r^2) • (1 : Op E) - r • (U+V)
  module

variable [CompleteSpace E]

theorem poisson_ray (hU : ‖U‖ ≤ 1) (hr : |r| ≤ 1/2) (hV : V*U = 1) :
    ((1+r^2) • (1 : Op E) - r • (U+V)) * ray U r = U - r • 1 := by
  have he := ray_eq hU hr
  rw [smul_mul_assoc] at he
  rw [sub_mul,smul_mul_assoc,one_mul,smul_mul_assoc,add_mul,ray_inverse hU hr hV,smul_add,
    ← sub_eq_iff_eq_add' |>.mpr he]
  module

theorem poisson_identity (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (h₁ : V*U = 1) (h₂ : U*V = 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (ha : |a| ≤ 1/8) :
    starter (insertOp (U+V) g a) g =
      (a*(1-ratio (g*a)^2)) • (ray U (ratio (g*a)) + ray V (ratio (g*a))) := by
  have hr := ratio_scale hg hg' ha
  have hA : ‖U+V‖ ≤ 2 := (norm_add_le_of_le hU hV).trans (by norm_num)
  have hi := half_unit (green_scale hg hg' (insert_norm hA hg hg' ha))
  apply hi.mul_left_cancel
  rw [starter,← mul_assoc,mul_inverse_cancel _ hi,one_mul,mul_smul,mul_smul_comm,
    mul_smul_comm,← smul_mul_assoc,poisson_factor,mul_add,poisson_ray hU hr h₁,
    add_comm U V,poisson_ray hV hr h₂,insertOp,beta]
  module

omit [CompleteSpace E] in
theorem starter_eq (h : IsUnit (1-g • W)) :
    starter W g = W + (g • W)*starter W g := by
  have he : (1-g • W)*starter W g = W := by rw [starter,← mul_assoc,mul_inverse_cancel _ h,one_mul]
  rw [sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

omit [CompleteSpace E] in
theorem starter_eq' (h : IsUnit (1-g • W)) :
    starter W g = W + starter W g*(g • W) := by
  have he : starter W g*(1-g • W) = W := by
    rw [starter,mul_assoc,show W*(1-g • W) = (1-g • W)*W by
      rw [mul_sub,sub_mul,one_mul,mul_one,mul_smul_comm,smul_mul_assoc],
      ← mul_assoc,inverse_mul_cancel _ h,one_mul]
  rw [mul_sub,mul_one] at he
  exact sub_eq_iff_eq_add.mp he

end
end FixedCayley
