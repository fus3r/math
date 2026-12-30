import Positioning.PulseReverseSpectral
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Pulse.Rev
open Finset Strip
noncomputable section

variable {n : ℕ}

def heat (f : Word n → Bool) (a : ℝ) (x : Word n) : ℝ :=
  synth (fun S => coeff f S * Real.exp (-(a * S.card))) x

def density (a : ℝ) (x y : Word n) : ℝ :=
  ∑ S : Finset (Fin n), Real.exp (-(a * S.card)) * wal S x * wal S y

theorem density_pos {a : ℝ} (ha : 0 ≤ a) (x y : Word n) : 0 ≤ density a x y := by
  have he : density a x y =
      ∏ i : Fin n, (1 + Real.exp (-a) * val (x i) * val (y i)) := by
    rw [Finset.prod_one_add]
    have hn (S : Finset (Fin n)) :
        Real.exp (-(a * S.card)) = Real.exp (-a) ^ S.card := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp [density, wal, hn, Finset.prod_mul_distrib]
  rw [he]
  refine Finset.prod_nonneg fun i _ => ?_
  have h := Real.exp_pos (-a)
  have hl := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  cases x i <;> cases y i <;> simp [val] <;> linarith

theorem density_sum (a : ℝ) (x : Word n) : (∑ y, density a x y) = (2:ℝ)^n := by
  unfold density
  rw [Finset.sum_comm, Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp [wal]
  · intro S _ hs
    have hh := wal_prod S ∅
    have he : (∑ y : Word n, wal S y) = 0 := by simpa [wal, hs] using hh
    rw [← Finset.mul_sum, he, mul_zero]
  · simp

theorem heat_sum (f : Word n → Bool) (a : ℝ) (x : Word n) :
    heat f a x = (∑ y, density a x y * val (f y)) / (2:ℝ)^n := by
  unfold heat synth coeff density
  simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro S _
  ring

@[simp] theorem abs_val (b : Bool) : |val b| = 1 := by cases b <;> simp [val]

theorem heat_bound (f : Word n → Bool) {a : ℝ} (ha : 0 ≤ a) (x : Word n) :
    |heat f a x| ≤ 1 := by
  rw [heat_sum, abs_div, abs_of_pos (show (0:ℝ) < 2 ^ n by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [one_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul, abs_val, mul_one, abs_of_nonneg (density_pos ha x _)]
  exact (density_sum a x).le

end
end Pulse.Rev

