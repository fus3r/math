import Positioning.PulseReverse

namespace Pulse
open Strip Finset Rev
noncomputable section

variable {n : ℕ}

theorem synth_inner (u v : Finset (Fin n) → ℝ) :
    (∑ x : Word n, synth u x * synth v x) / (2:ℝ)^n = ∑ S, u S * v S := by
  rw [div_eq_iff (by positivity)]
  unfold synth
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm]
  calc
    _ = ∑ T, u T * v S * (∑ x, wal S x * wal T x) := by
      apply Finset.sum_congr rfl
      intro T _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intros
      ring
    _ = _ := by simp [wal_prod, mul_ite]

theorem first_moment (f : Word n → Bool) :
    (∑ x : Word n, (sens f x : ℝ)) / (2:ℝ)^n =
      ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ) := by
  have hh := synth_inner (fun S => coeff f S * (S.card:ℝ)) (coeff f)
  simp only [lap_coeff, synth_coeff, mul_assoc, val_sq, mul_one] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intros
  ring

theorem second_moment (f : Word n → Bool) :
    (∑ x : Word n, (sens f x : ℝ)^2) / (2:ℝ)^n =
      ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^2 := by
  have hh := synth_isometry (fun S => coeff f S * (S.card:ℝ))
  have hs (b : Bool) : val b ^ 2 = 1 := by rw [sq, val_sq]
  simpa only [lap_coeff, mul_pow, hs, mul_one] using hh

theorem reverse_all (k n : ℕ) (f : Word n → Bool) (hk : 1 ≤ k) :
    (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ≤
      (32*(k:ℝ))^k * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) := by
  by_cases h : 3 ≤ k
  · exact reverse_bound k n f h
  have he : (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n =
      ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k := by
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
    · simpa only [pow_one] using first_moment f
    · exact second_moment f
  rw [he]
  apply le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => by positivity)
  have hc : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact one_le_pow₀ (by linarith)

end
end Pulse

