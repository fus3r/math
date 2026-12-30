import Positioning.PulseForget
import Mathlib.Tactic.Positivity

namespace Pulse
open Strip Finset Classical
noncomputable section

variable {n : ℕ}

abbrev Batch := (_ : ℕ) × (_ : ℕ) × PairPattern

def batches (d : ℕ) : Finset Batch :=
  (range (d+1)).sigma fun _ => (range (d+1)).sigma fun h => patterns d h

def item (f : Word n → Bool) (x : Word n) (d : ℕ) (j : Batch) (z : Labels n) : ℝ :=
  factors f x (maxTest (sens f) x d j.1) d j.2.1 j.2.2 z

theorem batch_card (k : ℕ) : (batches (2*k)).card ≤ 81^k := by
  have he (k : ℕ) : 2*k+1 ≤ 3^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have hs : (∑ h ∈ range (2*k+1), (patterns (2*k) h).card) = (2*k+1)*3^(2*k) := by
    rw [sum_congr rfl (fun h hh => card_patterns (Nat.le_of_lt_succ (mem_range.mp hh)))]
    simp
  simp only [batches,card_sigma,hs,sum_const,card_range,smul_eq_mul]
  calc
    _ ≤ 3^k * (3^k * 3^(2*k)) := Nat.mul_le_mul (he k) (Nat.mul_le_mul_right _ (he k))
    _ = _ := by rw [pow_mul, ← mul_pow, ← mul_pow]; rfl

theorem root_items (f : Word n → Bool) (x : Word n) {k : ℕ} {U : Finset (Fin n)}
    (hU : U ∈ layer n k) :
    rooted f U x =
      ∑ j ∈ batches (2*k) ×ˢ parts U, item f x (2*k) j.1 j.2 := by
  rw [rooted_factors f x (congrArg (2 * ·) (mem_layer.mp hU).symm)]
  simp only [sum_product, batches, sum_sigma,item]

theorem root_square (f : Word n → Bool) (x : Word n) {k : ℕ} {U : Finset (Fin n)}
    (hU : U ∈ layer n k) :
    rooted f U x ^ 2 ≤ ((81:ℝ)^k * 8^k) *
      ∑ j ∈ batches (2*k), ∑ z ∈ parts U, item f x (2*k) j z ^ 2 := by
  have hc := (parts_card U).trans_eq (congrArg (8 ^ ·) (mem_layer.mp hU))
  let D := batches (2*k) ×ˢ parts U
  have hh : (D.card:ℝ) ≤ (81:ℝ)^k * 8^k := by
    rw [show D.card = _ from card_product _ _]
    exact_mod_cast Nat.mul_le_mul (batch_card k) hc
  have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1:ℝ))
    (fun j => item f x (2*k) j.1 j.2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rw [root_items _ _ hU]
  refine h.trans ?_
  rw [show (∑ j ∈ D, item f x (2*k) j.1 j.2 ^ 2) = _ from sum_product _ _ _]
  exact mul_le_mul_of_nonneg_right hh (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem root_bound (f : Word n → Bool) (x : Word n) (k : ℕ) (M : ℝ) (hm : 0 ≤ M)
    (bound : ∀ j ∈ batches (2*k),
      (∑ U ∈ layer n k, ∑ z ∈ parts U, item f x (2*k) j z ^ 2) ≤ M) :
    (∑ U ∈ layer n k, rooted f U x ^ 2) ≤ (52488:ℝ)^k * M := by
  refine (sum_le_sum (fun _ hU => root_square f x hU)).trans ?_
  rw [← mul_sum, sum_comm]
  have h := sum_le_card_nsmul _ _ _ bound
  rw [nsmul_eq_mul] at h
  have hc : ((batches (2*k)).card:ℝ) ≤ 81^k := by exact_mod_cast batch_card k
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hc hm))
    (show (0:ℝ) ≤ 81^k * 8^k by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow, ← mul_pow]
  norm_num

end
end Pulse
