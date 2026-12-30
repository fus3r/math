import Positioning.Common

/-! Signed sensitive edges on the Boolean cube, with Huang's coordinate signs. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def sgn (i : Fin n) (x : Word n) : ℝ :=
  (-1 : ℝ) ^ ((univ.filter fun j => j < i ∧ x j = true).card)

def edge (f : Word n → Bool) (i : Fin n) (x : Word n) : ℝ :=
  if f (Strip.flip i x) = f x then 0 else sgn i x

def sens (f : Word n → Bool) (x : Word n) : ℕ :=
  (univ.filter fun i => f (Strip.flip i x) ≠ f x).card

private theorem sgn_flip_later {i j : Fin n} (h : i ≤ j) (x : Word n) :
    sgn i (Strip.flip j x) = sgn i x := by
  have he : (univ.filter fun k => k < i ∧ Strip.flip j x k = true) =
      (univ.filter fun k => k < i ∧ x k = true) := by
    ext k
    by_cases hk : k < i
    · simp [hk, flip_other (ne_of_lt (lt_of_lt_of_le hk h))]
    · simp [hk]
  unfold sgn
  rw [he]

private theorem sgn_flip_earlier_zero {i j : Fin n} (h : j < i) (x : Word n)
    (hx : x j = false) : sgn i (Strip.flip j x) = -sgn i x := by
  have he : (univ.filter fun k => k < i ∧ Strip.flip j x k = true) =
      insert j (univ.filter fun k => k < i ∧ x k = true) := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [h, hx]
    · simp [hk, flip_other hk]
  have hn : j ∉ (univ.filter fun k => k < i ∧ x k = true) := by simp [hx]
  unfold sgn
  rw [he, card_insert_of_notMem hn, pow_succ]
  simp

private theorem sgn_flip_earlier {i j : Fin n} (h : j < i) (x : Word n) :
    sgn i (Strip.flip j x) = -sgn i x := by
  cases hx : x j with
  | false => exact sgn_flip_earlier_zero h x hx
  | true =>
    have e := sgn_flip_earlier_zero h (Strip.flip j x) (by simp [hx])
    rw [Strip.flip_flip] at e
    simpa using (congrArg Neg.neg e).symm

@[simp] theorem sgn_flip (i : Fin n) (x : Word n) :
    sgn i (Strip.flip i x) = sgn i x :=
  sgn_flip_later (le_refl _) x

@[simp] theorem sgn_sq (i : Fin n) (x : Word n) : sgn i x * sgn i x = 1 := by
  unfold sgn
  rw [← sq, ← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]

@[simp] theorem abs_sgn (i : Fin n) (x : Word n) : |sgn i x| = 1 := by
  simp [sgn, abs_pow]

theorem sgn_anti {i j : Fin n} (h : i ≠ j) (x : Word n) :
    sgn i x * sgn j (Strip.flip i x) = -(sgn j x * sgn i (Strip.flip j x)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [sgn_flip_earlier h, sgn_flip_later h.le, mul_neg, mul_comm]
  · rw [sgn_flip_later h.le, sgn_flip_earlier h, mul_neg, neg_neg, mul_comm]

@[simp] theorem edge_flip (f : Word n → Bool) (i : Fin n) (x : Word n) :
    edge f i (Strip.flip i x) = edge f i x := by
  simp only [edge, Strip.flip_flip, sgn_flip]
  by_cases h : f x = f (Strip.flip i x)
  · simp [h]
  · simp [h, Ne.symm h]

@[simp] theorem abs_edge (f : Word n → Bool) (i : Fin n) (x : Word n) :
    |edge f i x| = if f (Strip.flip i x) = f x then 0 else 1 := by
  simp only [edge, apply_ite abs, abs_zero, abs_sgn]

end
end Pulse
