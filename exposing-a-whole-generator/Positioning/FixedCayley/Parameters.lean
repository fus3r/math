import Positioning.FixedCayley.SharpScale

/-! A choice of exponents for the final test and the subcritical
resolvent. The weights and widths are in the normalization of Edge. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

def displacement (k : ℕ) := mag k (-1/250)
def curvatureWeight (k : ℕ) := mag k (-12/250)
def resCap (k : ℕ) := mag k (9/1000)
def heavySize (k : ℕ) := mag k (-499/1000)
def smallRatio (k : ℕ) := mag k (-1/1000)

variable {n k : ℕ} {u : ℝ}

theorem eventual_scale : ∀ᶠ k : ℕ in atTop, SharpScale (smallRatio k) (heavySize k)
    (curvatureWeight k) (resCap k) (roughError k) (2*roughError k) (width k) := by
  filter_upwards [eventually_ge_atTop 2,mag_small (by norm_num : (-1/1000:ℝ) < 0)
    (by norm_num : (0:ℝ) < 1/8),
    mag_escape 2 (by norm_num :
      (-1+1/5000:ℝ)+9/1000 < (-1/1000)*2+(-499/1000)),
    mag_escape 100 (by norm_num :
      (-1/1000:ℝ)*3+(-499/1000)*2 < -1-1/3200),
    mag_escape 100 (by norm_num :
      (-1/1000:ℝ)+(-1+1/5000) < -1-1/3200)] with k hk hr he hc ht
  have hd : 0 < roughError k := mag_pos hk _
  have hT : 1 ≤ resCap k := (mag_zero k).symm.le.trans (mag_mono hk (by norm_num : (0:ℝ) ≤ 9/1000))
  refine ⟨mag_pos hk _,hr,mag_pos hk _,mag_pos hk _,hT,hd.le,by positivity,?_,?_,?_,?_,?_,?_⟩
  · unfold heavySize curvatureWeight
    rw [mag_pow]; exact mag_mono hk (by norm_num)
  · unfold heavySize smallRatio
    rw [mag_pow,mag_pow]; exact mag_mono hk (by norm_num)
  · unfold heavySize resCap smallRatio
    rw [mag_pow,mag_pow,mag_mul hk]; exact mag_mono hk (by norm_num)
  · unfold roughError resCap smallRatio heavySize
    rw [mul_assoc,mag_pow,mag_mul hk,mag_mul hk,Nat.cast_ofNat];exact he
  · unfold smallRatio heavySize
    rw [mul_assoc,mag_pow,mag_pow,mag_mul hk,Nat.cast_ofNat,Nat.cast_ofNat]; exact hc
  · unfold smallRatio roughError
    rw [mul_assoc,mag_mul hk]; exact ht

structure Subscale (k : ℕ) : Prop where
  large : 64 ≤ k
  small : displacement k ≤ 1/2
  room : 16/(k:ℝ) ≤ (displacement k)^2
  rough : 4*roughError k ≤ (displacement k)^2
  cap : 8/((displacement k)^2) ≤ resCap k

theorem eventual_subscale : ∀ᶠ k in atTop, Subscale k := by
  filter_upwards [eventually_ge_atTop 64,
    mag_small (by norm_num : (-1/250:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2),
    mag_escape 16 (by norm_num : (-1:ℝ) < (-1/250)*2),
    mag_escape 4 (by norm_num : (-1+1/5000:ℝ) < (-1/250)*2),
    mag_escape 8 (by norm_num : -((-1/250:ℝ)*2) < 9/1000)] with k hk hd h₁ h₂ h₃
  refine ⟨hk,hd,?_,?_,?_⟩
  · unfold displacement
    rw [mag_pow,Nat.cast_ofNat]
    rwa [← mag_inv,mag_one,← div_eq_mul_inv] at h₁
  · unfold displacement
    rw [mag_pow,Nat.cast_ofNat]; exact h₂
  · unfold displacement
    rw [div_eq_mul_inv,mag_pow,mag_inv,Nat.cast_ofNat]; exact h₃

namespace Subscale
variable (h : Subscale k)
include h
theorem two : 2 ≤ k := by have := h.large; omega
theorem pos : 0 < displacement k := mag_pos h.two _
theorem vpos : 0 < curvatureWeight k := mag_pos h.two _
theorem rough_pos : 0 < roughError k := mag_pos h.two _
theorem window (hu : |u| = light k) : Window k u (displacement k) :=
  ⟨by have := h.large; omega,hu,h.pos,h.small,h.room⟩

theorem width_le : width k ≤ roughError k :=
  mag_mono h.two (by norm_num : (-1-1/3200:ℝ) ≤ -1+1/5000)

theorem total_le : total k (1/16000) (width k) ≤ roughError k := by
  change total k (1/16000) (mag k (-1-1/3200)) ≤ mag k _
  rw [total_mag h.two]; exact mag_mono h.two (by norm_num)

theorem ratio_le : displacement k ≤ (smallRatio k)^2 := by
  unfold displacement smallRatio
  rw [mag_pow]; exact mag_mono h.two (by norm_num)

theorem incoming : light k ≤ smallRatio k * heavySize k := by
  unfold smallRatio heavySize
  rw [mag_mul h.two,show (-1/1000:ℝ)+(-499/1000) = -1/2 by norm_num]
  exact light_mag (by have := h.large; omega)
end Subscale

end
end FixedCayley
