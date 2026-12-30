import Positioning.Common

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def val (b : Bool) : ℝ := if b then -1 else 1

def wal (S : Finset (Fin n)) (x : Word n) : ℝ := ∏ i ∈ S, val (x i)

def coeff (f : Word n → Bool) (S : Finset (Fin n)) : ℝ :=
  (∑ x, val (f x) * wal S x) / (2:ℝ)^n

@[simp] theorem val_not (b : Bool) : val (!b) = -val b := by
  cases b <;> simp [val]

@[simp] theorem val_sq (b : Bool) : val b * val b = 1 := by
  cases b <;> simp [val]

theorem val_ne {b c : Bool} (h : b ≠ c) : val b = -val c := by
  cases b <;> cases c <;> simp_all [val]

@[simp] theorem wal_sq (S : Finset (Fin n)) (x : Word n) :
    wal S x * wal S x = 1 := by
  simp [wal, ← Finset.prod_mul_distrib]

theorem wal_flip_out {i : Fin n} {S : Finset (Fin n)} (h : i ∉ S) (x : Word n) :
    wal S (Strip.flip i x) = wal S x := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [flip_other (show j ≠ i by intro e; exact h (e ▸ hj))]

theorem wal_flip {i : Fin n} {S : Finset (Fin n)} (h : i ∈ S) (x : Word n) :
    wal S (Strip.flip i x) = -wal S x := by
  have aux (y : Word n) : wal S y = val (y i) * wal (S.erase i) y :=
    (Finset.mul_prod_erase _ _ h).symm
  rw [aux, aux x, wal_flip_out (notMem_erase i S), flip_same, val_not, neg_mul]

@[simp] theorem word_card (n : ℕ) : Fintype.card (Word n) = 2 ^ n := by
  simp [Strip.Word]

end
end Pulse

