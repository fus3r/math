import Positioning.Common
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Pulse
open Real
noncomputable section

/-- The factor left by the two different estimates for the two parts of a walk. -/
theorem optimize (r k : ℕ) (hk : 2 ≤ k) :
    (r : ℝ)^(2*k) * (k : ℝ)^(2*k) ≤
      ((k.factorial : ℝ) * (2*k / log k)^k)^2 * (k : ℝ)^r := by
  have hp : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl := log_pos hp
  have hk' : (0:ℝ) < k := lt_trans zero_lt_one hp
  have h2 : (0:ℝ) < 2 * k := by positivity
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfac := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hk'.le k)
  let a := (r : ℝ) * log k / (2 * k)
  have h : (r:ℝ) ≤ 2*k / log k * exp (a-1) := by
    calc
      _ = 2*k / log k * a := by dsimp [a]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa using Real.add_one_le_exp (a-1)) (by positivity)
  have he : exp (a-1) ^ (2*k) * exp k ^ 2 = (k:ℝ)^r := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_log (pow_pos hk' r),
      Real.log_pow]
    congr 1
    dsimp [a]
    push_cast
    field_simp
    ring
  calc
    _ ≤ (2*k/log k * exp (a-1)) ^ (2*k) * (exp k * (k.factorial : ℝ))^2 := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) h _)
        (by rw [Nat.mul_comm 2 k, pow_mul]; exact pow_le_pow_left₀ (by positivity) hfac _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_pow (exp _), ← he, mul_pow (k.factorial : ℝ), ← pow_mul, Nat.mul_comm k 2]
      ring

theorem optimize_parts (r t u k s : ℕ) (hk : 2 ≤ k) (he : r + t + u = k) :
    ((s : ℝ)^(2*(r+t)) * (r:ℝ)^(2*t+r) * (t:ℝ)^(2*t)) *
      ((r:ℝ)^r * ((s:ℝ)*r)^u * (u:ℝ)^u)^2 ≤
        ((k.factorial : ℝ) * (2*k / log k)^k * (s:ℝ)^k)^2 := by
  have hr : r ≤ k := by omega
  have ht : t ≤ k := by omega
  have hu : u ≤ k := by omega
  have hr' : (r:ℝ) ≤ k := by exact_mod_cast hr
  have ht' : (t:ℝ) ≤ k := by exact_mod_cast ht
  have hu' : (u:ℝ) ≤ k := by exact_mod_cast hu
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hb : (r:ℝ)^(2*k) * ((r:ℝ)^r * (t:ℝ)^(2*t) * (u:ℝ)^(2*u)) ≤
      ((k.factorial : ℝ) * (2*k / log k)^k)^2 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hk' r)).mp
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (optimize r k hk)
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) hr' r)
        (pow_le_pow_left₀ (by positivity) ht' (2*t)) (by positivity) (by positivity))
        (pow_le_pow_left₀ (by positivity) hu' (2*u)) (by positivity) (by positivity))
      (show (0:ℝ) ≤ (k:ℝ)^r by positivity)
    rwa [← pow_add, ← pow_add, ← pow_add, show r + 2*t + 2*u + r = 2*k by omega] at h
  rw [mul_pow (_ * (_ : ℝ)^k)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [← he]
  ring

end
end Pulse
