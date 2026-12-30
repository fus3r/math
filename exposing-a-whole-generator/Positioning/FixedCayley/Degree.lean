import Positioning.FixedCayley.Poly

/-! Simultaneous word polynomials with an explicit length bound and
an upper bound for the sum of absolute coefficients. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n d e : ℕ} {a b : ℝ} {X Y : FieldOp n} {F G : TreeOp}

inductive Expansion : ℕ → ℝ → FieldOp n → TreeOp → Prop where
  | zero (d : ℕ) : Expansion d 0 0 0
  | atom (w : Word) (d : ℕ) (hu : Uses n w) (hd : w.toWord.length ≤ d) :
      Expansion d 1 (wordOp n w) (shift w)
  | add {d : ℕ} {a b : ℝ} {X Y : FieldOp n} {F G : TreeOp} :
      Expansion d a X F → Expansion d b Y G → Expansion d (a+b) (X+Y) (F+G)
  | smul (x : ℝ) {d : ℕ} {a : ℝ} {X : FieldOp n} {F : TreeOp} :
      Expansion d a X F → Expansion d (|x| * a) (x • X) (x • F)
  | mono {d e : ℕ} {a b : ℝ} {X : FieldOp n} {F : TreeOp} :
      Expansion d a X F → d ≤ e → a ≤ b → Expansion e b X F

namespace Expansion

theorem one (n d : ℕ) : Expansion d 1 (1 : FieldOp n) 1 := by
  simpa only [map_one] using atom 1 d (uses_one n) (by simp)

theorem nonneg (h : Expansion d a X F) : 0 ≤ a := by
  induction h with
  | mono _ _ ha ih => exact ih.trans ha
  | _ => positivity

theorem mul (h : Expansion d a X F) (h' : Expansion e b Y G) :
    Expansion (d+e) (a*b) (X*Y) (F*G) := by
  induction h with
  | zero d => rw [zero_mul,zero_mul,zero_mul]; exact .zero _
  | add _ _ h₁ h₂ => rw [add_mul,add_mul,add_mul]; exact h₁.add h₂
  | smul x _ ih => rw [mul_assoc,smul_mul_assoc,smul_mul_assoc]; exact .smul x ih
  | mono _ hd ha ih =>
    exact ih.mono (Nat.add_le_add_right hd _) (mul_le_mul_of_nonneg_right ha h'.nonneg)
  | atom u d hu hd =>
    rw [one_mul]
    induction h' with
    | zero e => rw [mul_zero,mul_zero]; exact .zero _
    | add _ _ h₁ h₂ => rw [mul_add,mul_add]; exact h₁.add h₂
    | smul x _ ih => rw [mul_smul_comm,mul_smul_comm]; exact .smul x ih
    | mono _ he hb ih => exact ih.mono (Nat.add_le_add_left he _) hb
    | atom v e hv he =>
      rw [← map_mul,← map_mul]
      exact .atom _ _ (hu.mul hv) ((FreeGroup.toWord_mul_sublist u v).length_le.trans
        (by rw [List.length_append]; omega))

theorem pow (h : Expansion d a X F) (j : ℕ) : Expansion (d*j) (a^j) (X^j) (F^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero,pow_zero]; exact one _ _
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ,pow_succ]
    exact ih.mul h

theorem sub (h : Expansion d a X F) (h' : Expansion d b Y G) :
    Expansion d (a+b) (X-Y) (F-G) := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul,sub_eq_add_neg] using h.add (h'.smul (-1))

theorem lift (h : Expansion d a X F) : Expansion d a (prior X) F := by
  induction h with
  | zero => exact .zero _
  | atom w d hu hd =>
    rw [prior_wordOp hu]
    exact .atom _ _ (hu.mono (Nat.le_succ n)) hd
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul x _ ih => exact .smul x ih
  | mono _ hd ha ih => exact ih.mono hd ha

theorem next (n : ℕ) : Expansion 1 2 (nextLetter n) (branch n) := by
  rw [nextLetter_eq,branch,show (2:ℝ) = 1+1 by norm_num]
  exact (.add (.atom _ _ (outer_of n).1 (by simp))
    (.atom _ _ (outer_inv n).1 (by simp [FreeGroup.invRev])))

theorem walk (a : Weights) (n : ℕ) :
    Expansion 1 (mass a n * 2) (pathOp a n) (treeWalk a n) := by
  induction n with
  | zero =>
    have he : pathOp a 0 = 0 := by
      funext t i
      simp only [pathOp,H,FixedCayley.walk,Finset.univ_eq_empty,sum_empty,Pi.zero_apply]
    rw [he,treeWalk,mass,range_zero,sum_empty,sum_empty,zero_mul]
    exact .zero _
  | succ n ih =>
    rw [pathOp_step,treeWalk,sum_range_succ,mass,sum_range_succ,add_mul]
    exact ih.lift.add ((next n).smul (a n))

end Expansion

end
end FixedCayley
