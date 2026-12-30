import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Positioning.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Pulse.Rev
open Finset
noncomputable section

def c (r j : ℕ) : ℝ :=
  (-1:ℝ)^j * (r.factorial : ℝ)^2 /
    (((r-j).factorial : ℝ) * ((r+j).factorial : ℝ))

@[simp] theorem c_zero (r : ℕ) : c r 0 = 1 := by
  have hp : (r.factorial : ℝ) ≠ 0 := by positivity
  simp [c, sq, hp]

theorem c_next {r j : ℕ} (hj : j < r) :
    ((r:ℝ)+j+1) * c r (j+1) = -((r:ℝ)-j) * c r j := by
  have e : (r-j).factorial = (r-j) * (r-(j+1)).factorial := by
    conv_lhs => arg 1; rw [show r-j = r-(j+1)+1 by omega]
    rw [Nat.factorial_succ]
    congr 1
    omega
  have hn : (0:ℝ) < (r:ℝ)-j := by exact sub_pos.mpr (by exact_mod_cast hj)
  have h1 := Nat.factorial_pos (r-(j+1))
  have h2 := Nat.factorial_pos (r+j)
  unfold c
  rw [e, ← Nat.add_assoc, Nat.factorial_succ (r+j), pow_succ]
  push_cast [Nat.cast_sub hj.le]
  field_simp

theorem c_prev {r j : ℕ} (hj : j ≤ r) :
    (((r:ℝ)+1)^2 - (j:ℝ)^2) * c (r+1) j = ((r:ℝ)+1)^2 * c r j := by
  have h1 := Nat.factorial_pos (r-j)
  have h2 := Nat.factorial_pos (r+j)
  have hn : 0 < (r:ℝ) - j + 1 := by
    have hh : (j:ℝ) ≤ r := by exact_mod_cast hj
    linarith
  unfold c
  rw [show r+1-j = r-j+1 by omega, show r+1+j = r+j+1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub hj]
  field_simp
  ring

theorem c_abs (r j : ℕ) (hj : j ≤ r) : |c r j| ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j < r := hj
    have hh : (j:ℝ) < r := by exact_mod_cast hj'
    have hpos : (0:ℝ) < (r:ℝ)+j+1 := by positivity
    have h := congrArg (fun z : ℝ => |z|) (c_next hj')
    simp only [abs_mul, abs_neg, abs_of_pos hpos, abs_of_pos (sub_pos.mpr hh)] at h
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [h, mul_one]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hh.le) (ih hj'.le)).trans (by linarith)

theorem c_sum (r : ℕ) (hr : 0 < r) : 1 + 2 * ∑ j ∈ range r, c r (j+1) = 0 := by
  let g (j : ℕ) := ((r:ℝ)-j) * c r j
  have he (j : ℕ) (hj : j ∈ range r) :
      2 * (r:ℝ) * c r (j+1) = g (j+1) - g j := by
    unfold g
    push_cast
    linarith [c_next (mem_range.mp hj)]
  have hs : (2*(r:ℝ)) * (∑ j ∈ range r, c r (j+1)) = g r - g 0 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl he, Finset.sum_range_sub]
  have hp : (r:ℝ) ≠ 0 := by positivity
  apply (mul_eq_zero.mp (show (r:ℝ) * (1 + 2 * ∑ j ∈ range r, c r (j+1)) = 0 by
    simp [g] at hs
    linarith)).resolve_left hp

theorem recip_sum (r : ℕ) : (∑ j ∈ range r, 1 / ((j:ℝ)+1)^2) ≤ 2 := by
  let h (j : ℕ) := -(2 / ((j:ℝ)+1))
  have he (j : ℕ) : 1 / ((j:ℝ)+1)^2 ≤ h (j+1) - h j := by
    unfold h
    push_cast
    field_simp
    linarith
  have hs := Finset.sum_le_sum (s:=range r) (fun j _ => he j)
  rw [Finset.sum_range_sub] at hs
  have hh : 0 ≤ (2:ℝ)/(r+1) := by positivity
  apply hs.trans
  unfold h
  push_cast
  linarith

end
end Pulse.Rev

