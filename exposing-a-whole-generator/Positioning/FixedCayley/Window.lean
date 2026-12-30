import Positioning.FixedCayley.Radial

/-! A subcritical point whose displacement from the edge is quadratic
or larger. Only elementary estimates are needed uniformly in the prefix. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u δ : ℝ}

theorem light_sq (hk : 2 ≤ k) :
    light k ^ 2 = (2 * (k:ℝ)-1)/(2*((k:ℝ)-1))^2 := by
  rw [light,div_pow,sq_sqrt (by linarith [cast_two hk])]

theorem light_sq_upper (hk : 4 ≤ k) : light k ^ 2 ≤ 1/(k:ℝ) := by
  have h : 4 ≤ (k:ℝ) := by exact_mod_cast hk
  rw [light_sq (by omega),div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

theorem light_mass_upper (hk : 2 ≤ k) : 2*(k:ℝ)*light k^2 ≤ 1+8/(k:ℝ) := by
  have h := cast_two hk
  rw [light_sq hk,← mul_div_assoc,← sub_le_iff_le_add',div_sub_one (by nlinarith : (2*((k:ℝ)-1))^2 ≠ 0),
    div_le_div_iff₀ (by nlinarith) (by linarith)]
  nlinarith

structure Window (k : ℕ) (u δ : ℝ) : Prop where
  large : 4 ≤ k
  scale : |u| = light k
  pos : 0 < δ
  small : δ ≤ 1/2
  room : 16/(k:ℝ) ≤ δ^2

namespace Window
variable (h : Window k u δ)

include h
theorem kpos : 0 < (k:ℝ) := by linarith [cast_two (k := k) (by have := h.large;omega)]
theorem two : 2 ≤ k := le_trans (by decide : 2 ≤ 4) h.large
theorem tpos : 0 < 1-δ := by linarith [h.small]

theorem square : u^2 ≤ 1/(k:ℝ) := by
  rw [← sq_abs,h.scale]
  exact light_sq_upper h.large

theorem increment_eq : increment u = step k := increment_light h.two h.scale

theorem mass (hn : n ≤ k) : 2*(n:ℝ)*u^2 ≤ 1+δ/4 := by
  have hn' : (n:ℝ) ≤ (k:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ 2*(k:ℝ)*u^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 2*(k:ℝ)*light k^2 := by rw [← h.scale,sq_abs]
    _ ≤ 1+8/(k:ℝ) := light_mass_upper h.two
    _ ≤ _ := by
      have hh : 16/(k:ℝ) = 2*(8/(k:ℝ)) := by ring
      nlinarith [h.room,h.small,h.pos]

theorem fourth (hn : n ≤ k) : 2*(n:ℝ)*u^4 ≤ δ^2/4 := by
  have hm : 2*(n:ℝ)*u^2 ≤ 2 := by linarith [h.mass hn,h.small]
  calc
    _ = (2*(n:ℝ)*u^2)*u^2 := by ring
    _ ≤ 2*(1/(k:ℝ)) := mul_le_mul hm h.square (sq_nonneg _) (by norm_num)
    _ = (16/(k:ℝ))/8 := by ring
    _ ≤ _ := by linarith [h.room,sq_nonneg δ]

theorem subcritical (hn : n ≤ k) : 2*(n:ℝ)*((1-δ)*u)^2 < 1 := by
  have ht : (1-δ)^2 ≤ 1-δ := by nlinarith [h.small,h.pos]
  calc
    _ = (2*(n:ℝ)*u^2)*(1-δ)^2 := by ring
    _ ≤ (1+δ/4)*(1-δ) := mul_le_mul (h.mass hn) ht (sq_nonneg _) (by linarith [h.pos])
    _ < _ := by nlinarith [h.pos]

theorem upper (n : ℕ) : edgeAt u (1-δ) n ≤ barrier k n + 2*δ := by
  have ht : (1-δ)⁻¹ ≤ 1+2*δ := by
    rw [inv_le_iff_one_le_mul₀ h.tpos]
    nlinarith [h.pos,h.small]
  have hb := beta_le_increment h.tpos.le (by linarith [h.pos]) u
  rw [h.increment_eq] at hb
  rw [edgeAt,barrier]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n)]

theorem lower (hn : n ≤ k) : barrier k n + δ^2/2 ≤ edgeAt u (1-δ) n := by
  have ht : 1+δ+δ^2 ≤ (1-δ)⁻¹ := by
    rw [← one_div,le_div_iff₀ h.tpos]
    linarith [pow_pos h.pos 3]
  have hb := beta_lower h.tpos.le (by linarith [h.pos]) u
  rw [edgeAt,barrier,← h.increment_eq]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (increment_le u) (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (h.mass hn) h.pos.le,h.fourth hn]
end Window

end
end FixedCayley
