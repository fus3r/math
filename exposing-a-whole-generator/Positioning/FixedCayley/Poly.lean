import Positioning.FixedCayley.Letters
import Positioning.FixedCayley.Tree

/-! Simultaneous evaluation in the finite and free models. The support
predicate applies before evaluation, so arbitrary cancellation in the
finite groups is harmless. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {P Q R : Word → Prop} {X Y : FieldOp n} {F G : TreeOp}

inductive Poly (P : Word → Prop) : FieldOp n → TreeOp → Prop where
  | zero : Poly P 0 0
  | atom (w : Word) (h : P w) : Poly P (wordOp n w) (shift w)
  | add {X Y : FieldOp n} {F G : TreeOp} : Poly P X F → Poly P Y G → Poly P (X+Y) (F+G)
  | smul (x : ℝ) {X : FieldOp n} {F : TreeOp} : Poly P X F → Poly P (x • X) (x • F)

theorem Poly.sub (h : Poly P X F) (h' : Poly P Y G) : Poly P (X-Y) (F-G) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (Poly.smul (-1) h')

theorem Poly.one (hp : P 1) : Poly P (1 : FieldOp n) 1 := by
  simpa only [map_one] using (Poly.atom (n := n) 1 hp)

theorem Poly.mono (h : Poly P X F) (hp : ∀ w, P w → Q w) : Poly Q X F := by
  induction h with
  | zero => exact .zero
  | atom w hw => exact .atom w (hp _ hw)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul x _ ih => exact .smul x ih

theorem Poly.mul (h : Poly P X F) (h' : Poly Q Y G)
    (hp : ∀ u v, P u → Q v → R (u*v)) : Poly R (X*Y) (F*G) := by
  induction h with
  | zero => simpa only [zero_mul] using (Poly.zero (n := n) (P := R))
  | add _ _ h₁ h₂ => rw [add_mul,add_mul]; exact h₁.add h₂
  | smul x _ ih => rw [smul_mul_assoc,smul_mul_assoc]; exact .smul x ih
  | atom u hu =>
    induction h' with
    | zero => rw [mul_zero,mul_zero]; exact .zero
    | add _ _ h₁ h₂ => rw [mul_add,mul_add]; exact h₁.add h₂
    | smul x _ ih => rw [mul_smul_comm,mul_smul_comm]; exact .smul x ih
    | atom v hv => rw [← map_mul,← map_mul]; exact .atom _ (hp _ _ hu hv)

theorem Poly.lift (h : Poly P X F) (hp : ∀ w, P w → Uses n w) : Poly P (prior X) F := by
  induction h with
  | zero => exact .zero
  | atom w hw => rw [prior_wordOp (hp w hw)]; exact .atom _ hw
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul x _ ih => exact .smul x ih

theorem Poly.center (h : Poly (Uses n) X F) :
    Poly (OldPart n) (X - mean F • (1 : FieldOp n)) (F - mean F • (1 : TreeOp)) := by
  induction h with
  | zero => simpa only [mean_zero,zero_smul,sub_zero] using
      (Poly.zero (n := n) (P := OldPart n))
  | atom u hu =>
    by_cases he : u = 1
    · subst u
      rw [map_one,map_one,mean_one,one_smul,one_smul,sub_self,sub_self]
      exact .zero
    rw [mean_shift,ite_eq_right he,zero_smul,zero_smul,sub_zero,sub_zero]
    exact .atom _ ⟨hu,he⟩
  | add _ _ h₁ h₂ =>
    rw [mean_add,add_smul,add_smul,add_sub_add_comm,add_sub_add_comm (a := (_ : TreeOp))]
    exact h₁.add h₂
  | smul x _ ih =>
    rw [mean_smul,mul_smul,mul_smul,← smul_sub,← smul_sub]
    exact .smul x ih

theorem Poly.controlled {X : FieldOp (n+1)} {c : ℝ} (h : Poly (Fresh n) X F)
    (hm : Mixing c) : Controlled X c := by
  induction h with
  | zero => exact controlled_zero _ _
  | atom w hw => exact hm n w hw
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul x _ ih => exact ih.smul x

theorem Poly.cyclic (h : Poly P X F) (h' : Poly Q Y G) :
    mean (F*G) = mean (G*F) := by
  induction h with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [add_mul,mul_add,mean_add,h₁,h₂]
  | smul x _ ih => simp only [smul_mul_assoc,mul_smul_comm,mean_smul,ih]
  | atom u hu =>
    induction h' with
    | zero => simp
    | add _ _ h₁ h₂ => simp only [add_mul,mul_add,mean_add,h₁,h₂]
    | smul x _ ih => simp only [smul_mul_assoc,mul_smul_comm,mean_smul,ih]
    | atom v hv =>
      rw [← map_mul,← map_mul,mean_shift,mean_shift]
      exact if_congr mul_eq_one_comm rfl rfl

def branch (n : ℕ) := shift (FreeGroup.of n) + shift (FreeGroup.of n)⁻¹
def treeWalk (a : Weights) (n : ℕ) : TreeOp := ∑ i ∈ range n, a i • branch i

theorem poly_nextLetter (n : ℕ) : Poly (Outer n) (nextLetter n) (branch n) := by
  rw [nextLetter_eq]
  exact (Poly.atom _ (outer_of n)).add (.atom _ (outer_inv n))

theorem poly_walk (a : Weights) (n : ℕ) :
    Poly (Uses n) (pathOp a n) (treeWalk a n) := by
  induction n with
  | zero =>
    have he : pathOp a 0 = 0 := by
      funext t i
      simp only [pathOp,H,walk,Finset.univ_eq_empty,sum_empty,Pi.zero_apply]
    rw [he,treeWalk,range_zero,sum_empty]
    exact .zero
  | succ n ih =>
    rw [pathOp_step,treeWalk,sum_range_succ]
    exact ((ih.lift (fun _ h => h)).mono fun _ h => h.mono (Nat.le_succ n)).add
      (.smul _ ((poly_nextLetter n).mono fun _ h => h.1))

end
end FixedCayley
