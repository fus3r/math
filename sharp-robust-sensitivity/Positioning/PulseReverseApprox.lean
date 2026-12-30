import Positioning.PulseReverseHeat
import Positioning.PulseReverseScalar

namespace Pulse.Rev
open Finset Strip
noncomputable section

variable {n : ℕ}

def err (f : Word n → Bool) (r : ℕ) (a : ℝ) (x : Word n) : ℝ :=
  synth (fun S => coeff f S * eps r a S.card) x

theorem err_iso (f : Word n → Bool) (r : ℕ) (a : ℝ) :
    (∑ x, err f r a x ^ 2) / (2:ℝ)^n =
      ∑ S, coeff f S ^ 2 * eps r a S.card ^ 2 := by
  unfold err
  rw [synth_isometry]
  simp [mul_pow]

theorem err_eq (f : Word n → Bool) (r : ℕ) {a : ℝ} (ha : 0 < a) (x : Word n) :
    err f r a x = (sens f x : ℝ) * val (f x) +
      (2/a) * ∑ j ∈ range r, c r (j+1) / jSq j *
        (val (f x) - heat f (jSq j * a) x) := by
  rw [← lap_coeff f x]
  simp_rw [← synth_coeff f]
  unfold heat err synth eps rem
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h (j : ℕ) :
      -(jSq j) * (a * (S.card:ℝ)) = -(jSq j * a * (S.card:ℝ)) := by ring
  simp_rw [h]
  rw [add_div, mul_add, add_mul, mul_div_cancel_left₀ _ ha.ne']
  congr 1
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem err_sup (f : Word n → Bool) (r : ℕ) {a : ℝ} (ha : 0 < a) (x : Word n) :
    |err f r a x - (sens f x : ℝ) * val (f x)| ≤ 8/a := by
  rw [err_eq f r ha x, add_sub_cancel_left, abs_mul, abs_of_pos (show (0:ℝ)<2/a by positivity)]
  have he (j : ℕ) (hj : j ∈ range r) :
      |c r (j+1) / jSq j * (val (f x) - heat f (jSq j*a) x)| ≤
        (1 / ((j:ℝ)+1)^2) * 2 := by
    have hp : 0 < jSq j := by unfold jSq; positivity
    rw [abs_mul, abs_div, abs_of_pos hp]
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (c_abs r _ (mem_range.mp hj)) hp.le
    · apply (abs_sub _ _).trans
      rw [abs_val]
      linarith [heat_bound f (mul_pos hp ha).le x]
    · exact abs_nonneg _
    · positivity
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum he) (by positivity)).trans
  rw [← Finset.sum_mul]
  calc
    _ ≤ 2/a * (2*2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (recip_sum r) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem err_lower (f : Word n → Bool) (r : ℕ) {t : ℝ} (ht : 0 < t) (x : Word n)
    (hx : t ≤ (sens f x : ℝ)) :
    (sens f x : ℝ)^2 ≤ 4 * err f r (16/t) x ^ 2 := by
  have hh := err_sup f r (show 0 < 16/t by positivity) x
  rw [show (8:ℝ)/(16/t) = t/2 by field_simp; ring] at hh
  have he := abs_sub_abs_le_abs_sub (err f r (16/t) x) ((sens f x:ℝ) * val (f x))
  have hg := abs_sub_abs_le_abs_sub ((sens f x:ℝ) * val (f x)) (err f r (16/t) x)
  rw [abs_sub_comm, abs_mul, abs_val, mul_one, abs_of_nonneg (Nat.cast_nonneg _)] at hg
  have hn : (sens f x : ℝ) ≤ 2 * |err f r (16/t) x| := by linarith
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  rw [mul_pow, sq_abs] at h
  norm_num at h
  exact h

end
end Pulse.Rev

