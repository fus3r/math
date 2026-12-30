import Positioning.FixedCayley.Seed

/-! Powers of the degree parameter. Comparing exponents allows constants
to be absorbed before fixing the number of generators. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

def mag (k : ℕ) (a : ℝ) := (k:ℝ)^a

variable {k : ℕ} {a b : ℝ}

@[simp] theorem mag_zero (k : ℕ) : mag k 0 = 1 := Real.rpow_zero _
@[simp] theorem mag_one (k : ℕ) : mag k 1 = k := Real.rpow_one _
theorem mag_pos (hk : 2 ≤ k) (a : ℝ) : 0 < mag k a :=
  rpow_pos_of_pos (zero_lt_one.trans (cast_large hk)) a
theorem mag_mono (hk : 2 ≤ k) (hab : a ≤ b) : mag k a ≤ mag k b :=
  rpow_le_rpow_of_exponent_le (cast_large hk).le hab

theorem mag_mul (hk : 2 ≤ k) (a b : ℝ) : mag k a * mag k b = mag k (a+b) :=
  (rpow_add (zero_lt_one.trans (cast_large hk)) _ _).symm

theorem mag_div (hk : 2 ≤ k) (a b : ℝ) : mag k a / mag k b = mag k (a-b) :=
  (rpow_sub (zero_lt_one.trans (cast_large hk)) _ _).symm

theorem mag_pow (k : ℕ) (a : ℝ) (j : ℕ) : (mag k a)^j = mag k (a*j) :=
  (rpow_mul_natCast (Nat.cast_nonneg _) _ _).symm

theorem mag_inv (k : ℕ) (a : ℝ) : (mag k a)⁻¹ = mag k (-a) :=
  (rpow_neg (Nat.cast_nonneg _) _).symm

theorem mag_escape (C : ℝ) (hab : a < b) :
    ∀ᶠ k : ℕ in atTop, C * mag k a ≤ mag k b :=
  absorb tendsto_natCast_atTop_atTop C hab

theorem mag_small (ha : a < 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, mag k a ≤ c := by
  filter_upwards [mag_escape c⁻¹ ha] with k hk
  rwa [mag_zero,inv_mul_le_iff₀ hc,mul_one] at hk

theorem mag_large (ha : 0 < a) (c : ℝ) :
    ∀ᶠ k : ℕ in atTop, c ≤ mag k a := by
  simpa only [mag_zero,mul_one] using mag_escape c ha

theorem light_mag (hk : 4 ≤ k) : light k ≤ mag k (-1/2) := by
  have hk' : 2 ≤ k := by omega
  rw [← sq_le_sq₀ (light_pos hk').le (mag_pos hk' _).le,mag_pow]
  rw [show (-1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,← mag_inv,mag_one,← one_div]
  exact light_sq_upper hk

theorem total_mag (hk : 2 ≤ k) (a b : ℝ) : total k a (mag k b) = mag k (a+b) :=
  mag_mul hk _ _

end
end FixedCayley
