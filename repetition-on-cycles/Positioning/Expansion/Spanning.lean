import Positioning.Expansion.Words
import Positioning.Blocks.Cycle

/-! A cyclic permutation and one matrix unit generate all matrix
units by words of length bounded in terms of the block size. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words Matrix Blocks
open scoped Matrix
variable {N : Type} [Fintype N] [DecidableEq N] {n p : ℕ} [Fact p.Prime]

def monomial (e : N ≃ Fin (n+1)) (k : N × N) :=
  List.replicate (e k.1).val false ++ [true] ++ List.replicate (-e k.2).val false

omit [Fintype N] [DecidableEq N] in
theorem monomial_length (e : N ≃ Fin (n+1)) (k : N × N) :
    (monomial e k).length ≤ 2*n+1 := by
  simp only [monomial,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  have h := (e k.1).isLt
  have t := (-e k.2).isLt
  omega

variable {F : Type} [Field F]

theorem perm_power (σ : Equiv.Perm N) (k : ℕ) :
    (Frames.inc F σ)^k = Frames.inc F (σ^k : Equiv.Perm N) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; exact inc_id.symm
  | succ k ih =>
    rw [pow_succ,ih,Frames.inc_comp,pow_succ]
    rfl

theorem shift_single (σ : Equiv.Perm N) (u j : N) :
    Frames.inc F σ * Matrix.single u j (1:F) = Matrix.single (σ u) j 1 := by
  ext a b
  by_cases hb : b = j
  · subst b
    rw [mul_single_apply_same,Frames.inc_apply,mul_one]
    simp [Matrix.single_apply,eq_comm]
  rw [mul_single_apply_of_ne _ _ _ _ _ hb]
  simp [Ne.symm hb]

theorem single_shift (σ : Equiv.Perm N) (i j : N) :
    Matrix.single i (σ j) (1:F) * Frames.inc F σ = Matrix.single i j 1 := by
  ext a b
  rw [Frames.mul_inc]
  simp [Matrix.single_apply]

def witness (e : N ≃ Fin (n+1)) (p : ℕ) : Bool → Mat N (ZMod p)
  | false => Frames.inc _ (turn e)
  | true => Matrix.single (e.symm 0) (e.symm 0) 1

theorem witness_eq (e : N ≃ Fin (n+1)) (i j : N) :
    word (witness e p) (monomial e (i,j)) = Matrix.single i j 1 := by
  simp only [word,monomial,List.map_append,List.map_replicate,List.map_cons,List.map_nil,
    List.prod_append,List.prod_replicate,List.prod_cons,List.prod_nil,mul_one,witness,
    perm_power,shift_single]
  have hi : (turn e ^ (e i).val) (e.symm 0) = i := by
    apply e.injective
    simp [turn_pow]
  have hj : (turn e ^ (-e j).val) j = e.symm 0 := by
    apply e.injective
    simp [turn_pow]
  rw [hi,← hj,single_shift]

end
end Multiplicity.Expansion

