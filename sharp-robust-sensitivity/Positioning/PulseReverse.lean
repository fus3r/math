import Positioning.PulseReverseApprox
import Positioning.PulseReverseDyadic
import Mathlib.Data.Nat.Log

namespace Pulse
open Strip Finset
noncomputable section

namespace Rev

variable {n : ℕ}

theorem pointwise (f : Word n → Bool) (x : Word n) (r : ℕ) :
    (sens f x : ℝ)^(r+2) ≤
      ∑ j ∈ range n, 4*(2*(2:ℝ)^j)^r * err f r (16/2^j) x ^ 2 := by
  by_cases hs : sens f x = 0
  · rw [hs, Nat.cast_zero, zero_pow (by omega : r+2 ≠ 0)]
    exact Finset.sum_nonneg fun _ _ => by positivity
  let j := Nat.log 2 (sens f x)
  have hn : sens f x ≤ n := by
    simpa [sens] using (Finset.card_filter_le (univ : Finset (Fin n))
      (fun i => f (Strip.flip i x) ≠ f x))
  have hj : j ∈ range n := Finset.mem_range.mpr ((Nat.log_lt_self 2 hs).trans_le hn)
  have hlo : (2:ℝ)^j ≤ sens f x := by exact_mod_cast Nat.pow_log_le_self 2 hs
  have hhi : (sens f x:ℝ) ≤ 2*2^j := by
    have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (sens f x)
    change sens f x < 2^(j+1) at hh
    rw [pow_succ'] at hh
    exact_mod_cast hh.le
  apply le_trans _ (Finset.single_le_sum (f:=fun i => 4*(2*(2:ℝ)^i)^r *
    err f r (16/2^i) x ^ 2) (fun _ _ => by positivity) hj)
  rw [pow_add]
  apply (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hhi r)
    (err_lower f r (by positivity) x hlo) (sq_nonneg _) (by positivity)).trans_eq
  ring

theorem reverse_sharp (f : Word n → Bool) (r : ℕ) (hr : 0 < r) :
    (∑ x : Word n, (sens f x : ℝ)^(r+2)) / (2:ℝ)^n ≤
      (24 * (32*(r:ℝ))^r) * ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^(r+2) := by
  let w (j : ℕ) : ℝ := 4 * (2*(2:ℝ)^j)^r
  have hs := Finset.sum_le_sum (s:=univ) (fun x _ => pointwise f x r)
  apply (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ (2:ℝ)^n)).trans
  rw [Finset.sum_comm]
  change ((∑ j ∈ range n, ∑ x, w j * err f r (16/2^j) x ^ 2) / (2:ℝ)^n) ≤ _
  calc
    _ = ∑ j ∈ range n, w j * (∑ x, err f r (16/2^j) x ^ 2) / (2:ℝ)^n := by
      simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ j ∈ range n, ∑ S : Finset (Fin n), coeff f S ^ 2 *
        (w j * eps r (16/2^j) S.card ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_div_assoc, err_iso, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ring
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      rw [← Finset.mul_sum, mul_left_comm (24*_)]
      exact mul_le_mul_of_nonneg_left (dyadic_bound n r hr (Nat.cast_nonneg _)) (sq_nonneg _)

theorem reverse_factor (r : ℕ) :
    24 * (32*(r:ℝ))^r ≤ (32*((r+2:ℕ):ℝ))^(r+2) := by
  rw [pow_add, mul_comm 24]
  push_cast
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · nlinarith [Nat.cast_nonneg (α:=ℝ) r, sq_nonneg (r:ℝ)]
  · norm_num
  · positivity

end Rev

theorem reverse_bound (k n : ℕ) (f : Word n → Bool) (hk : 3 ≤ k) :
    (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ≤
      (32*(k:ℝ))^k * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, k = r+2 := ⟨k-2, by omega⟩
  subst k
  apply (Rev.reverse_sharp f r (by omega)).trans
  exact mul_le_mul_of_nonneg_right (Rev.reverse_factor _) (Finset.sum_nonneg fun _ _ => by positivity)

theorem reverse_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (k n : ℕ) (f : Word n → Bool), 3 ≤ k →
      (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ≤
      (C*(k:ℝ))^k * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) :=
  ⟨32, by norm_num, reverse_bound⟩

end
end Pulse

