import Positioning.PulseWal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem pulse_orthogonal (x y : Word n) :
    (∑ S : Finset (Fin n), wal S x * wal S y) =
      if x = y then (2:ℝ)^n else 0 := by
  have he : (∑ S : Finset (Fin n), wal S x * wal S y) =
      ∏ i : Fin n, (1 + val (x i) * val (y i)) := by
    rw [Finset.prod_one_add]
    simp [wal, Finset.prod_mul_distrib]
  rw [he]
  by_cases h : x = y
  · subst y
    simp [one_add_one_eq_two]
  · simp only [h, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [val_ne hi, neg_mul]

def pulseTransform (g : Word n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ x, g x * wal S x) / (2:ℝ)^n

theorem pulse_parseval (g : Word n → ℝ) :
    (∑ S : Finset (Fin n), pulseTransform g S ^ 2) =
      (∑ x, g x ^ 2) / (2:ℝ)^n := by
  have he : (∑ S : Finset (Fin n), (∑ x, g x * wal S x)^2) =
      (∑ x, g x ^ 2) * (2:ℝ)^n := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    calc
      _ = ∑ y, (g x * g y) * (∑ S : Finset (Fin n), wal S x * wal S y) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by simp [pulse_orthogonal, mul_ite]
  simp only [pulseTransform, div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, he]
  field_simp

theorem pulse_bessel (f : Word n → Bool) (U : Finset (Fin n)) (W : Word n → ℝ) (c : ℝ)
    (h : ∀ S : Finset (Fin n), U ⊆ S →
      (∑ x, val (f x) * wal S x * W x) = c * (∑ x, val (f x) * wal S x)) :
    (∑ S : Finset (Fin n), if U ⊆ S then c ^ 2 * coeff f S ^ 2 else 0)
      ≤ (∑ x, W x ^ 2) / (2:ℝ)^n := by
  let g (x : Word n) := val (f x) * W x
  have hg (x : Word n) : g x ^ 2 = W x ^ 2 := by
    unfold g
    rw [mul_pow, sq (val (f x)), val_sq, one_mul]
  have hp := pulse_parseval g
  simp_rw [hg] at hp
  rw [← hp]
  apply Finset.sum_le_sum
  intro S _
  by_cases hu : U ⊆ S
  · have he : pulseTransform g S = c * coeff f S := by
      unfold pulseTransform coeff
      rw [← mul_div_assoc, ← h S hu]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      unfold g
      ring
    simp only [hu, ite_true, he, mul_pow, le_refl]
  · simp only [hu, ite_false]
    exact sq_nonneg _

end
end Pulse

