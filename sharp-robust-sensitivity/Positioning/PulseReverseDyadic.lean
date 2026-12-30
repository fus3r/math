import Positioning.PulseReverseScalar

namespace Pulse.Rev
open Finset
noncomputable section

theorem dyadic_gap {y z : ℝ} (hy : 0 < y) (hz : 0 ≤ z) :
    min y (z^2/y) ≤ 6 * (z^2/(y+z) - z^2/(2*y+z)) := by
  have he : z^2/(y+z) - z^2/(2*y+z) = z^2*y/((y+z)*(2*y+z)) := by
    field_simp
    ring
  rw [he, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rcases le_total y z with h|h
  · have hb : (y+z)*(2*y+z) ≤ (2*z)*(3*z) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    apply (mul_le_mul (min_le_left y _) hb (by positivity) hy.le).trans_eq
    ring
  · have hb : (y+z)*(2*y+z) ≤ (2*y)*(3*y) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    apply (mul_le_mul (min_le_right y _) hb (by positivity) (by positivity)).trans_eq
    field_simp
    ring

theorem dyadic_sum (N r : ℕ) (hr : 0 < r) {z : ℝ} (hz : 0 ≤ z) :
    (∑ j ∈ range N, min (((2:ℝ)^j)^r) (z^2/((2:ℝ)^j)^r)) ≤ 6*z := by
  let g (j : ℕ) := z^2 / (((2:ℝ)^j)^r + z)
  have he (j : ℕ) :
      min (((2:ℝ)^j)^r) (z^2/((2:ℝ)^j)^r) ≤ 6 * (g j - g (j+1)) := by
    apply (dyadic_gap (by positivity) hz).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    rw [pow_succ, mul_pow, mul_comm (((2:ℝ)^j)^r)]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r from hr)
  have hs := Finset.sum_le_sum (s:=range N) (fun j _ => he j)
  rw [← Finset.mul_sum, Finset.sum_range_sub'] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sub_le_self _ (show 0 ≤ g N by unfold g; positivity)).trans
  unfold g
  apply (div_le_iff₀ (by positivity)).mpr
  simp
  nlinarith

theorem dyadic_point (r : ℕ) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 < t) :
    t^r * eps r (16/t) b ^ 2 ≤
      b^2 * min (t^r) (((16*(r:ℝ)*b)^r)^2 / t^r) := by
  rw [mul_min_of_nonneg _ _ (sq_nonneg b)]
  apply le_min
  · rw [mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (eps_nonneg _ (by positivity) hb) (eps_le _ (by positivity) hb) _)
      (by positivity)
  · apply (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (eps_nonneg _ (by positivity) hb) (eps_power _ (by positivity) hb) _)
      (by positivity)).trans_eq
    rw [show (r:ℝ)*(16/t)*b = (16*r*b)/t by ring, div_pow, mul_pow, div_pow]
    field_simp

theorem dyadic_bound (N r : ℕ) (hr : 0 < r) {b : ℝ} (hb : 0 ≤ b) :
    (∑ j ∈ range N, 4 * (2*(2:ℝ)^j)^r * eps r (16/2^j) b ^ 2) ≤
      24 * (32*(r:ℝ))^r * b^(r+2) := by
  have he (j : ℕ) :
      4 * (2*(2:ℝ)^j)^r * eps r (16/2^j) b ^ 2 ≤
        (4 * 2^r * b^2) * min (((2:ℝ)^j)^r) (((16*(r:ℝ)*b)^r)^2/((2:ℝ)^j)^r) := by
    rw [mul_pow, ← mul_assoc, mul_assoc (4*2^r), mul_assoc (4*2^r)]
    exact mul_le_mul_of_nonneg_left (dyadic_point _ hb (by positivity)) (by positivity)
  have hs := Finset.sum_le_sum (s:=range N) (fun j _ => he j)
  rw [← Finset.mul_sum] at hs
  apply hs.trans
  apply (mul_le_mul_of_nonneg_left
    (dyadic_sum N r hr (z := (16*(r:ℝ)*b)^r) (by positivity)) (by positivity)).trans_eq
  rw [show (32:ℝ)*r = 2*(16*r) by ring, mul_pow 2, mul_pow (16*(r:ℝ)), pow_add]
  ring

end
end Pulse.Rev

