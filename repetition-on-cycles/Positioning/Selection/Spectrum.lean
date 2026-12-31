import Positioning.Selection.Population
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Spectral reduction for the finite signed population. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {N : Type} [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]

namespace Population
variable (U : Population N m p)

theorem symmetric (x y : U.E) : ⟪U.op x,y⟫ = ⟪x,U.op y⟫ := by
  rw [op,op,Draw.mean,Draw.mean,avg_inner,inner_avg]
  let e : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  apply Fintype.expect_equiv e
  intro u
  rw [avg_inner,inner_avg]
  apply expect_congr rfl
  intro v _
  unfold F
  split
  · cases u
    · exact (real_inner_comm _ _).trans ((U.part_symm y x v).symm.trans (real_inner_comm _ _))
    exact U.part_symm x y v
  simp

def linear : U.E →ₗ[ℝ] U.E where
  toFun := U.op
  map_add' x y := by
    refine ext_inner_right ℝ fun z => ?_
    rw [inner_add_left,U.symmetric,U.symmetric,U.symmetric,inner_add_left]
  map_smul' c x := by
    refine ext_inner_right ℝ fun z => ?_
    rw [real_inner_smul_left,U.symmetric,U.symmetric,real_inner_smul_left]
    rfl

theorem contraction (x : U.E) : ‖U.op x‖ ≤ ‖x‖ := by
  refine (norm_avg _).trans (expect_bound fun u => ?_)
  exact (norm_avg _).trans (expect_bound (U.bound x u))

theorem quadratic {δ : ℝ} (h : ∀ a : ℝ, δ ≤ |a| → |a| ≤ 1 →
    ∀ x : U.E, ‖x‖ = 1 → U.op x = a • x → False) (v : U.E) :
    |⟪U.op v,v⟫| ≤ δ * ‖v‖^2 := by
  have hs : U.linear.IsSymmetric := U.symmetric
  let e := hs.eigenvectorBasis rfl
  let a := hs.eigenvalues rfl
  have he (i) : U.op (e i) = a i • e i := hs.apply_eigenvectorBasis rfl i
  have ha (i) : |a i| ≤ δ := by
    have hh := U.contraction (e i)
    rw [he,norm_smul,Real.norm_eq_abs,e.norm_eq_one,mul_one] at hh
    exact (lt_of_not_ge (fun hn => h _ hn hh _ (e.norm_eq_one _) (he i))).le
  rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner,← e.sum_inner_mul_inner v v,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [U.symmetric,he,real_inner_smul_right,real_inner_comm (e i),mul_assoc,abs_mul,
    ← sq,abs_pow, sq_abs]
  exact mul_le_mul_of_nonneg_right (ha _) (sq_nonneg _)

end Population

end
end Multiplicity.Selection

