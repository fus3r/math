import Positioning.FixedCayley.SharpScale

/-! The sign of the curvature coefficient makes a lower bound sufficient.
The unused part of the denominator absorbs its deficiency. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

namespace SharpScale
variable {r s v T Δ e w a g : ℝ} (h : SharpScale r s v T Δ e w)

include h
theorem finish {B D M C N : ℝ} (ha : 0 ≤ a) (ha' : a ≤ r*s) (hg : 1-r^2 ≤ g) (hg' : g ≤ 1)
    (hN : 0 ≤ N) (hD : 0 ≤ D)
    (h₁ : a*B ≤ r*D + 2*a*C - a*s*M + (2*a*s + 10*r^3*s^2 + 4*r*Δ)*N)
    (h₂ : 2*a*C ≤ (1-3*r)*D + (1+6*r)*a^2*M)
    (h₃ : v*((2-3*r^2)*N-M) ≤ D) :
    a*B ≤ D + (beta a g + w/2)*N := by
  have hc := h.coeff_nonneg ha ha'
  have hu : coeff r s a * ((2-3*r^2)*N-M) ≤ r*D := by
    calc
      _ = coeff r s a / v * (v*((2-3*r^2)*N-M)) := by have := h.vpos; field_simp
      _ ≤ coeff r s a / v * D := mul_le_mul_of_nonneg_left h₃ (div_nonneg hc h.vpos.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.coeff_div ha') hD
  have he := mul_le_mul_of_nonneg_right (h.cancel ha ha' hg hg') hN
  have hw : 30*r^3*s^2+4*r*Δ ≤ w/2 := by
    have := h.rpos
    have := h.spos
    linarith [h.cost,h.tiny,show 0 ≤ r^3*s^2 by positivity]
  unfold coeff at hu he
  linarith [mul_nonneg h.rpos.le hD,mul_le_mul_of_nonneg_right hw hN]

end SharpScale

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {D : Op E} {r a M : ℝ}

theorem scaled_cross (hD : IsSelfAdjoint D) (hd : Lower D 0)
    (hr : 0 < r) (hr' : r ≤ 1/8) (a : ℝ) (x y : E) (hm : form D y ≤ M) :
    2*a*pair (D x) y ≤ (1-3*r)*form D x + (1+6*r)*a^2*M := by
  have hh := lower_cross hD hd ((1-3*r) • x) (a • y)
  rw [ContinuousLinearMap.map_smul_of_tower,pair_smul_left,pair_smul_right,
    form_rsmul,form_rsmul] at hh
  have hm' : 0 ≤ M := by linarith [hd y]
  have hc : 1 ≤ (1-3*r)*(1+6*r) := by nlinarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-3*r by linarith)
  linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg a),mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ a^2*M)]

omit [FiniteDimensional ℂ E] in
theorem norm_step_sq {s r T : ℝ} (hs : 0 < s) {x y : E} (hy : ‖y‖ ≤ T*‖x‖)
    (hh : (1+s*T)^2 ≤ 1+3*r^2) :
    ‖x+s • y‖^2 ≤ (1+3*r^2)*‖x‖^2 := by
  have he : ‖x+s • y‖ ≤ (1+s*T)*‖x‖ := by
    rw [add_mul,one_mul,mul_assoc]
    exact norm_add_le_of_le le_rfl ((norm_scaled hy s).trans_eq (by rw [abs_of_pos hs]))
  refine (pow_le_pow_left₀ (norm_nonneg _) he _).trans ?_
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

end
end FixedCayley
