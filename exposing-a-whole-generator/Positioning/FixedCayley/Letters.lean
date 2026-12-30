import Positioning.FixedCayley.Words
import Positioning.FixedCayley.Cost

/-! Evaluation of reduced words on every block of a sample. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open FreeGroup
variable {n : ℕ} {u v w : Word}

def wordOp (n : ℕ) : Word →* FieldOp n where
  toFun w t i := op (block t.1 i).rep (evaluate t.2 w)
  map_one' := by
    funext t i
    ext x
    simp [op]
  map_mul' u v := by
    funext t i
    ext x
    simp [op]

theorem wordOp_inv (n : ℕ) (w : Word) (t : Draw n) (i : Index t.1) :
    wordOp n w⁻¹ t i = star (wordOp n w t i) := by
  change op (block t.1 i).rep (evaluate t.2 w⁻¹) = _
  rw [_root_.map_inv]
  exact inv_eq_adjoint (block t.1 i).unitary _

theorem wordOp_norm (n : ℕ) (w : Word) (t : Draw n) (i : Index t.1) :
    ‖wordOp n w t i‖ ≤ 1 := norm_op_le (block t.1 i).unitary _

theorem wordOp_bounded (n : ℕ) (w : Word) : Bounded (wordOp n w) :=
  ⟨1,one_pos,Eventually.of_forall (wordOp_norm n w)⟩

theorem prior_wordOp (h : Uses n w) : prior (wordOp n w) = wordOp (n+1) w := by
  funext t i
  apply congrArg (op (block t.1 i).rep)
  apply eval_congr
  intro j hj
  rw [padded,padded,dite_eq_left (h _ hj),dite_eq_left ((h _ hj).trans (Nat.lt_succ_self _))]
  rfl

theorem nextLetter_eq (n : ℕ) :
    nextLetter n = wordOp (n+1) (of n) + wordOp (n+1) (of n)⁻¹ := by
  funext t i
  rw [Pi.add_apply,Pi.add_apply,wordOp_inv]
  unfold nextLetter letter
  change _ = op (block t.1 i).rep (evaluate t.2 (of n)) +
    star (op (block t.1 i).rep (evaluate t.2 (of n)))
  rw [eval_last]
  rfl

/-- The conditional mixing input involves one fixed word at a time.
The constants can depend on that word and the number of old generators. -/
def Mixing (c : ℝ) : Prop :=
  ∀ (n : ℕ) (w : Word), Fresh n w → Controlled (wordOp (n+1) w) c

end
end FixedCayley
