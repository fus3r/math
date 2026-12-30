import Positioning.PulseBlocks

namespace Pulse
open Strip Finset
noncomputable section

variable {n L : ℕ}

theorem pulse_zero_wal (S : Finset (Fin n)) (hs : S.Nonempty) :
    (∑ x : Word n, wal S x) = 0 := by
  obtain ⟨i,hi⟩ := hs
  let e : Word n ≃ Word n := ⟨Strip.flip i, Strip.flip i, Strip.flip_flip i, Strip.flip_flip i⟩
  have he := e.sum_comp (wal S)
  change (∑ x : Word n, wal S (Strip.flip i x)) = _ at he
  simp only [wal_flip hi, Finset.sum_neg_distrib] at he
  linarith

theorem pulse_parity_row (hL : 0 < L) (y : Word n) :
    (∑ x : Word (n*L), if packParity n L x = y then (2:ℝ)^n else 0) = (2:ℝ)^(n*L) := by
  simp_rw [← pulse_orthogonal]
  rw [Finset.sum_comm, Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp [wal]
  · intro S _ hs
    have hh : (pBlocks L S).Nonempty := by
      rw [← Finset.card_pos, pBlocks_card]
      exact Nat.mul_pos (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)) hL
    simp_rw [packParity_wal]
    rw [← Finset.sum_mul, pulse_zero_wal _ hh, zero_mul]
  · simp

theorem pulse_uniform (hL : 0 < L) (g : Word n → ℝ) :
    (∑ x : Word (n*L), g (packParity n L x)) / (2:ℝ)^(n*L) = (∑ y, g y) / (2:ℝ)^n := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  calc
    _ = ∑ x : Word (n*L), ∑ y : Word n,
        g y * (if packParity n L x = y then (2:ℝ)^n else 0) := by
      rw [Finset.sum_mul]
      simp [mul_ite]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.mul_sum, pulse_parity_row hL]

theorem packParity_coeff (hL : 0 < L) (f : Word n → Bool) (S : Finset (Fin n)) :
    coeff (f ∘ packParity n L) (pBlocks L S) = coeff f S := by
  simp only [coeff, Function.comp_apply, ← packParity_wal]
  exact pulse_uniform hL (fun y => val (f y) * wal S y)

theorem packParity_mean (hL : 0 < L) (f : Word n → Bool) (k : ℕ) :
    (∑ x, (sens (f ∘ packParity n L) x : ℝ)^k) / (2:ℝ)^(n*L) =
    (L:ℝ)^k * ((∑ y, (sens f y : ℝ)^k) / (2:ℝ)^n) := by
  simp only [packParity_sens, Nat.cast_mul, mul_pow]
  rw [← Finset.sum_mul, mul_div_right_comm, pulse_uniform hL (fun y => (sens f y : ℝ)^k), mul_comm]

end
end Pulse

