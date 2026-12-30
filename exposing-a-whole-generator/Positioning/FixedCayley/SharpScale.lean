import Positioning.FixedCayley.RoughBound
import Positioning.FixedCayley.Green

/-! Numerical conditions for the final positivity argument. The heavy
letter has size s, the incoming letter at most r*s. The parameter v is
the weight of the curvature test and T bounds its resolvent vector. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

structure SharpScale (r s v T Δ e w : ℝ) : Prop where
  rpos : 0 < r
  small : r ≤ 1/8
  spos : 0 < s
  vpos : 0 < v
  tlarge : 1 ≤ T
  rough : 0 ≤ Δ
  gap : 0 ≤ e
  weight : s^2 ≤ v
  step : s^2 ≤ r^2
  remainder : s*T^2 ≤ r^2
  shift : e*T ≤ r^2*s
  cost : 100*r^3*s^2 ≤ w
  tiny : 100*r*Δ ≤ w

namespace SharpScale
variable {r s v T Δ e w a g : ℝ} (h : SharpScale r s v T Δ e w)

def coeff (r s a : ℝ) := a*s - (1+6*r)*a^2

include h
theorem tpos : 0 < T := by linarith [h.tlarge]
theorem r2 : r^2 ≤ 1 := by nlinarith [h.rpos,h.small]

theorem coeff_nonneg (ha : 0 ≤ a) (ha' : a ≤ r*s) : 0 ≤ coeff r s a := by
  have hr := h.rpos
  have hs := h.spos
  have he : (1+6*r)*a ≤ s := by
    calc
      _ ≤ (1+6*r)*(r*s) := mul_le_mul_of_nonneg_left ha' (by positivity)
      _ = ((1+6*r)*r)*s := by ring
      _ ≤ _ := mul_le_of_le_one_left hs.le (by nlinarith [h.small])
  unfold coeff
  linarith [mul_le_mul_of_nonneg_right he ha]

theorem coeff_le (a : ℝ) : coeff r s a ≤ a*s :=
  sub_le_self _ (mul_nonneg (by linarith [h.rpos]) (sq_nonneg _))

theorem coeff_div (ha' : a ≤ r*s) : coeff r s a/v ≤ r := by
  rw [div_le_iff₀ h.vpos]
  linarith [h.coeff_le a,mul_le_mul_of_nonneg_right ha' h.spos.le,
    mul_le_mul_of_nonneg_left h.weight h.rpos.le]

theorem cancel (ha : 0 ≤ a) (ha' : a ≤ r*s) (hg : 1-r^2 ≤ g) (hg' : g ≤ 1) :
    2*a*s - (2-3*r^2) * coeff r s a ≤ beta a g + 20*r^3*s^2 := by
  have hr := h.rpos
  have hs := h.spos
  have ha2 : a^2 ≤ r^2*s^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ha ha' _
  have hay : a*s ≤ r*s^2 := by linarith [mul_le_mul_of_nonneg_right ha' hs.le]
  have hl : a^2 ≤ r^2 := ha2.trans (mul_le_of_le_one_right (sq_nonneg _)
    (h.step.trans h.r2))
  have hb : 2*a^2-4*r^2*a^2 ≤ beta a g := by
    have hh := beta_lower (by linarith [h.r2] : 0 ≤ g) hg' a
    linarith [mul_le_mul_of_nonneg_left hg (sq_nonneg a),
      mul_le_mul_of_nonneg_left hl (sq_nonneg a)]
  have he : (12*r+4*r^2)*a^2 ≤ 16*r^3*s^2 := by
    calc
      _ ≤ (16*r)*(r^2*s^2) := mul_le_mul (by nlinarith [h.small]) ha2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hh := mul_le_mul_of_nonneg_left ((h.coeff_le a).trans hay) (sq_nonneg r)
  have hc : coeff r s a = a*s-(1+6*r)*a^2 := rfl
  linarith [show 0 < r^3*s^2 by positivity]

theorem norm_factor : (1+s*T)^2 ≤ 1+3*r^2 := by
  have he : s*T ≤ r^2 :=
    (mul_le_mul_of_nonneg_left (show T ≤ T^2 by nlinarith [h.tlarge]) h.spos.le).trans h.remainder
  have ht := h.tpos
  have hs := h.spos
  nlinarith [mul_le_mul_of_nonneg_left (he.trans h.r2) (by positivity : 0 ≤ s*T)]

theorem remainder_cost (ha : 0 ≤ a) (ha' : a ≤ r*s) :
    a/s * ((2*s^2+Δ)*(1+3*r^2) + 2*s^3*T^2 + 2*s*e*T) ≤
      2*a*s + 10*r^3*s^2 + 4*r*Δ := by
  have hr := h.rpos
  have hs := h.spos
  have hd := h.rough
  have h₁ := mul_le_mul_of_nonneg_left h.r2 hd
  have h₂ := mul_le_mul_of_nonneg_left h.remainder (sq_nonneg s)
  have h₃ := mul_le_mul_of_nonneg_left h.shift hs.le
  have he : (2*s^2+Δ)*(1+3*r^2) + 2*s^3*T^2 + 2*s*e*T ≤
      2*s^2+(10*r^2*s^2+4*Δ) := by linarith
  refine (mul_le_mul_of_nonneg_left he (div_nonneg ha hs.le)).trans ?_
  rw [mul_add,show a/s*(2*s^2) = 2*a*s by field_simp]
  have hy : a/s ≤ r := (div_le_iff₀ hs).mpr ha'
  linarith [mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ 10*r^2*s^2+4*Δ)]

end SharpScale

end
end FixedCayley
