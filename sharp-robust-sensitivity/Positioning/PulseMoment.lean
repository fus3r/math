import Positioning.PulseKernel
import Positioning.PulseBessel
import Mathlib.Data.Nat.Choose.Basic

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem pulse_factor (f : Word n → Bool) (k : ℕ) :
    (∑ U ∈ powersetCard k (univ : Finset (Fin n)), ∑ S : Finset (Fin n),
        if U ⊆ S then (k.factorial:ℝ) ^ 2 * coeff f S ^ 2 else 0) =
    (k.factorial : ℝ) * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k : ℝ)) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h : (powersetCard k (univ : Finset (Fin n))).filter (fun U => U ⊆ S) =
      powersetCard k S := by
    ext U
    simp [Finset.mem_powersetCard, and_comm]
  rw [← Finset.sum_filter, h, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

theorem moment_sq (f : Word n → Bool) (k : ℕ) (W : Finset (Fin n) → Word n → ℝ)
    (hw : ∀ U : Finset (Fin n), U.card = k → ∀ S : Finset (Fin n), U ⊆ S →
      (∑ x, val (f x) * wal S x * W U x) = ∑ x, val (f x) * wal S x * walkSum f U x) :
    (k.factorial : ℝ) * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k : ℝ)) ≤
      (∑ x : Word n, ∑ U ∈ powersetCard k (univ : Finset (Fin n)), W U x ^ 2) / (2:ℝ)^n := by
  rw [← pulse_factor]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun U hu => ?_
  have hc := (Finset.mem_powersetCard.mp hu).2
  rw [← div_eq_mul_inv]
  apply pulse_bessel
  intro S hs
  rw [hw U hc S hs, walk_identity f hs, hc]

end
end Pulse

