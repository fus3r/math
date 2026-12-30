import Positioning.PulseBase
import Positioning.PulseWal
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

abbrev Signed (n : ℕ) := Matrix (Word n) (Word n) ℝ

def moveM (V : Finset (Fin n)) (g : Fin n → Word n → ℝ) : Signed n :=
  Matrix.of fun x y => ∑ i ∈ V, if flip i x = y then g i x else 0

theorem moveM_mul (V : Finset (Fin n)) (g : Fin n → Word n → ℝ)
    (M : Signed n) (x y : Word n) :
    (moveM V g * M) x y = ∑ i ∈ V, g i x * M (flip i x) y := by
  simp only [moveM, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul]

theorem moveM_square (V : Finset (Fin n)) :
    moveM V sgn ^ 2 = (V.card:ℝ) • (1 : Signed n) := by
  ext x y
  let a (i j : Fin n) : ℝ :=
    sgn i x * (if flip j (flip i x) = y then sgn j (flip i x) else 0)
  have he (i j : Fin n) : a i j + a j i =
      if i = j then 2 * (1 : Signed n) x y else 0 := by
    unfold a
    by_cases h : i = j
    · subst j
      simp only [Strip.flip_flip, sgn_flip, Matrix.one_apply, ite_true]
      split_ifs <;> simp [sgn_sq]
      norm_num
    · rw [flip_comm j i]
      simp only [h, ite_false, mul_ite, mul_zero, sgn_anti h]
      split <;> simp
  rw [sq, moveM_mul, Matrix.smul_apply, smul_eq_mul]
  have hu : (∑ i ∈ V, ∑ j ∈ V, (a i j + a j i)) =
      (V.card:ℝ) * (2 * (1 : Signed n) x y) := by
    simp_rw [he]
    rw [Finset.sum_eq_card_nsmul (b := 2 * (1 : Signed n) x y)
      (fun i hi => by simp [hi]), nsmul_eq_mul]
  have hc : (∑ i ∈ V, ∑ j ∈ V, a j i) = ∑ i ∈ V, ∑ j ∈ V, a i j :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib, hc] at hu
  simp only [moveM, Matrix.of_apply, Finset.mul_sum]
  change (∑ i ∈ V, ∑ j ∈ V, a i j) = _
  linarith

def offEdge (f : Word n → Bool) (i : Fin n) (x : Word n) : ℝ :=
  if f (flip i x) = f x then sgn i x else 0

theorem on_entry (f : Word n → Bool) (V : Finset (Fin n)) (x y : Word n) :
    moveM V (edge f) x y = if f y = f x then 0 else moveM V sgn x y := by
  simp only [moveM, Matrix.of_apply]
  by_cases h : f y = f x
  · simp only [h, ite_true]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : flip i x = y <;> simp [hi, edge, h]
  · simp only [h, ite_false]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : flip i x = y <;> simp [hi, edge, h]

theorem off_entry (f : Word n → Bool) (V : Finset (Fin n)) (x y : Word n) :
    moveM V (offEdge f) x y = if f y = f x then moveM V sgn x y else 0 := by
  simp only [moveM, Matrix.of_apply]
  by_cases h : f y = f x
  · simp only [h, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : flip i x = y <;> simp [hi, offEdge, h]
  · simp only [h, ite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : flip i x = y <;> simp [hi, offEdge, h]

theorem on_off_square (f : Word n → Bool) (V : Finset (Fin n)) :
    moveM V (edge f) ^ 2 + moveM V (offEdge f) ^ 2 =
      (V.card:ℝ) • (1 : Signed n) := by
  ext x y
  have he : (moveM V (edge f) ^ 2 + moveM V (offEdge f) ^ 2) x y =
      if f x = f y then (moveM V sgn ^ 2) x y else 0 := by
    simp only [sq, Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    by_cases h : f x = f y
    · simp only [h, ite_true]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [on_entry, off_entry, h]
      by_cases hg : f z = f y
      · simp [hg]
      · simp [hg, Ne.symm hg]
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp only [on_entry, off_entry]
      cases ha : f x <;> cases hb : f y <;> cases hc : f z <;> simp_all
  rw [he, moveM_square]
  by_cases hx : x = y
  · simp [hx]
  · simp [hx]

def diagSign (f : Word n → Bool) (S : Finset (Fin n)) : Signed n :=
  Matrix.diagonal fun x => val (f x) * wal S x

theorem off_anti (f : Word n → Bool) {V S : Finset (Fin n)} (h : V ⊆ S) :
    moveM V (offEdge f) * diagSign f S =
      -(diagSign f S * moveM V (offEdge f)) := by
  ext x y
  simp only [diagSign, Matrix.neg_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    moveM, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases hg : flip i x = y
  · subst y
    by_cases hs : f (flip i x) = f x <;>
      simp [offEdge, hs, wal_flip (h hi)]
    ring
  · simp [hg]


theorem trace_pulse_power {B C G : Signed n} {r : ℝ} (hs : B^2 + C^2 = r • (1 : Signed n))
    (ha : C * G = -(G * C)) (k : ℕ) :
    (G * (B ^ (2*k))).trace = r^k * G.trace := by
  have hc : Commute C (B^2) := by
    have e : B^2 = r • (1 : Signed n) - C^2 := eq_sub_of_add_eq hs
    rw [e]
    show C * _ = _ * C
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sq,
      mul_assoc C C C]
  rw [pow_mul]
  induction k with
  | zero => simp
  | succ k ih =>
    have hz : (G * (B^2)^k * (C^2)).trace = 0 := by
      have hh := Matrix.trace_mul_comm (G * (B^2)^k * C) C
      rw [mul_assoc (G * _) C C, ← sq, ← mul_assoc C _ C, ← mul_assoc C G _,
        ha, neg_mul, neg_mul, Matrix.trace_neg, mul_assoc G C _, (hc.pow_right k).eq,
        ← mul_assoc G _ C, mul_assoc (G * _) C C, ← sq] at hh
      linarith
    have he := congrArg (fun M => (G * (B^2)^k * M).trace) hs
    simp only [mul_add, Matrix.trace_add, hz, add_zero, mul_smul_comm, mul_one,
      Matrix.trace_smul, smul_eq_mul, ih] at he
    rw [pow_succ, ← mul_assoc, he, pow_succ]
    ring

theorem trace_pulse (f : Word n → Bool) {V S : Finset (Fin n)} (h : V ⊆ S) (k : ℕ) :
    (∑ x : Word n, val (f x) * wal S x * (moveM V (edge f) ^ (2*k)) x x) =
    (V.card:ℝ)^k * ∑ x, val (f x) * wal S x := by
  have e := trace_pulse_power (on_off_square f V) (off_anti f h) k
  simpa only [diagSign, Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq] using e

end
end Pulse
