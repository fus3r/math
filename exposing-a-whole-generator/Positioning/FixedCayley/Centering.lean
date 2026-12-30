import Positioning.FixedCayley.Polynomial

/-! Removing old words from the first two orders of an increment.
The centered difference is supported on words involving the incoming
generator. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {X Y : FieldOp (n+1)} {B C A : FieldOp n} {F : TreeOp}

def Centered (X : FieldOp (n+1)) (B : FieldOp n) := Supported (Fresh n) (X-prior B)

theorem Centered.old (B : FieldOp n) : Centered (prior B) B := by
  unfold Centered
  rw [sub_self]
  exact Poly.zero.supported

theorem Centered.fresh (h : Supported (Fresh n) X) : Centered X 0 := by
  change Supported (Fresh n) (X-0)
  rwa [sub_zero]

theorem Centered.add (h : Centered X B) (h' : Centered Y C) : Centered (X+Y) (B+C) := by
  rw [Centered,prior_add,add_sub_add_comm]
  exact Supported.add h h'

theorem Centered.sub (h : Centered X B) (h' : Centered Y C) : Centered (X-Y) (B-C) := by
  change Supported (Fresh n) (X-Y-(prior B-prior C))
  rw [sub_sub_sub_comm]
  exact Supported.sub h h'

theorem Centered.smul (h : Centered X B) (x : ℝ) : Centered (x • X) (x • B) := by
  rw [Centered,prior_smul,← smul_sub]
  exact Supported.smul h _

theorem Centered.left (h : Centered X B) (ha : Coupled A F) :
    Centered (prior A * X) (A*B) := by
  rw [Centered,prior_mul,← mul_sub]
  exact (ha.lift fun _ hu => hu).forget.mul h fun _ _ hu hv => hv.left hu

theorem Centered.right (h : Centered X B) (ha : Coupled A F) :
    Centered (X * prior A) (B*A) := by
  rw [Centered,prior_mul,← sub_mul]
  exact Supported.mul h (ha.lift fun _ hu => hu).forget fun _ _ hu hv => hu.right hv

theorem centered_letter (n : ℕ) : Centered (nextLetter n) 0 :=
  Centered.fresh ((poly_nextLetter n).supported.mono fun _ h => h.fresh)

theorem letter_square (n : ℕ) :
    Supported (Outer n) (nextLetter n * nextLetter n - (2:ℝ) • (1 : FieldOp (n+1))) := by
  have hh (u : Word) (hu : Outer n (u^2)) :
      Supported (Outer n) (wordOp (n+1) u * wordOp (n+1) u) := by
    rw [← map_mul,← sq]
    exact (Poly.atom _ hu).supported
  have hp := (hh _ (outer_pow n 2 (by decide))).add (hh _ (outer_inv_pow n 2 (by decide)))
  rw [nextLetter_eq,add_mul,mul_add,mul_add,← map_mul _ _ (FreeGroup.of n)⁻¹,
    mul_inv_cancel,map_one,← map_mul _ (FreeGroup.of n)⁻¹ (FreeGroup.of n),inv_mul_cancel,map_one,
    two_smul]
  convert hp using 1
  abel

theorem center_pair (h : Coupled A F) :
    Centered (nextLetter n * prior A * nextLetter n) ((2*mean F) • (1 : FieldOp n)) := by
  have hq := (h.center.lift fun _ hu => hu.1).forget
  have hv := (poly_nextLetter n).supported
  have ht := (hv.join hq hv).add ((letter_square n).smul (mean F))
  have he : prior (A - mean F • (1 : FieldOp n)) =
      prior A - mean F • (1 : FieldOp (n+1)) := rfl
  rw [he,mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,smul_sub,
    sub_add_sub_cancel,smul_smul,mul_comm (mean F)] at ht
  exact ht.mono fun _ hu => hu.fresh

end
end FixedCayley
