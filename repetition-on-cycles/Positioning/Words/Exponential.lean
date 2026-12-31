import Positioning.Words.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The private letter exponential. Addition on a line uses the binomial
identity only to the single-label truncation degree, even if the global
nilpotence height is larger than the characteristic.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

def CharOK (F : Type*) [Field F] (m : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ m → (k : F) ≠ 0

theorem CharOK.factorial (h : CharOK F m) {k : ℕ} (hk : k ≤ m) :
    (k.factorial : F) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (h _ (by omega) hk) (ih (by omega))

def tensor (X : A → F) (w : List A) : F := (w.map X).prod

@[simp] theorem tensor_nil (X : A → F) : tensor X [] = 1 := rfl
@[simp] theorem tensor_cons (X : A → F) (a : A) (w : List A) :
    tensor X (a::w) = X a * tensor X w := by simp [tensor]

@[simp] theorem tensor_append (X : A → F) (u v : List A) :
    tensor X (u++v) = tensor X u * tensor X v := by simp [tensor]

theorem tensor_smul (c : F) (X : A → F) (w : List A) :
    tensor (c • X) w = c^w.length * tensor X w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [tensor_cons,ih,length_cons,pow_succ,tensor_cons,Pi.smul_apply,smul_eq_mul]; ring

def rawExp (X : A → F) : Raw A F := fun w => tensor X w / w.length.factorial

@[simp] theorem exp_nil (X : A → F) : rawExp X [] = 1 := by simp [rawExp]
@[simp] theorem exp_single (X : A → F) (a : A) : rawExp X [a] = X a := by simp [rawExp]

theorem exp_sum {w : List A} (h : CharOK F m) (hw : w.length ≤ m)
    (X : A → F) (a b : F) :
    conv (rawExp (a • X)) (rawExp (b • X)) w = rawExp ((a+b) • X) w := by
  rw [conv_sum,rawExp,tensor_smul,add_pow,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkw := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have he : (w.length.factorial : F) = w.length.choose k * (k.factorial : F) *
      (w.length-k).factorial := by
    rw [← Nat.cast_mul,← Nat.cast_mul,Nat.choose_mul_factorial_mul_factorial hkw]
  have ha := h.factorial (hkw.trans hw)
  have hb := h.factorial (show w.length-k ≤ m by omega)
  have hc := h.factorial hw
  have hx : tensor X w = tensor X (w.take k) * tensor X (w.drop k) := by
    rw [← tensor_append,take_append_drop]
  simp only [rawExp,tensor_smul,length_take_of_le hkw,length_drop,hx]
  field_simp
  rw [he]
  ring

@[simp] theorem raw_zero : rawExp (0 : A → F) = delta := by
  funext w
  cases w with
  | nil => exact exp_nil _
  | cons => simp [rawExp,delta]

end
end Multiplicity.Words

