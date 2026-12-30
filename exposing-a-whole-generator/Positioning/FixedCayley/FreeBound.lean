import Positioning.FixedCayley.Forest
import Positioning.FixedCayley.Ratio

/-! The exact tree upper bound, retaining the entire energy at the
root and in any unused generator's cone. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {I : Finset ℕ} {a : Weights} {n : ℕ} {z : ℝ}

theorem increment_square (a : ℝ) :
    (increment a/2)*(1+increment a/2) = a^2 := by
  unfold increment
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+4*a^2)]

theorem edge_young (a x y : ℝ) :
    2*|a| * x*y ≤ increment a/2*x^2 + (1+increment a/2)*y^2 := by
  have h : 0 < 1+increment a/2 := by linarith [increment_nonneg a]
  apply le_of_mul_le_mul_left _ h
  have he : |a|^2 = (increment a/2)*(1+increment a/2) := by rw [increment_square,sq_abs]
  have hs := sq_nonneg ((1+increment a/2)*y - |a| * x)
  rw [sub_sq,mul_pow,mul_pow,he] at hs
  linarith

theorem branch_bound (a : ℝ) (j : ℕ) (x : Tree) :
    |form (a • branch j) x| ≤ increment a * ‖x‖^2 + form (sector j) x := by
  rw [tree_form_smul,branch_decomp,form_add,form_star_tree,← two_mul,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := edge_young a ‖outward j x‖ ‖sector j x‖
  rw [outward_energy,← proj_form (sector_sa j) (sector_sq j)] at he
  linarith [mul_le_mul_of_nonneg_left (outward_bound j x) (show 0 ≤ 2*|a| by positivity)]

def treeEdge (I : Finset ℕ) (a : Weights) := 1 + ∑ j ∈ I, increment (a j)

theorem freeSum_bound (I : Finset ℕ) (a : Weights) (x : Tree) :
    |form (freeSum I a) x| ≤ (∑ j ∈ I, increment (a j))*‖x‖^2 + form (cones I) x := by
  rw [freeSum,form_sum,cones,form_sum,sum_mul,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => branch_bound _ _ _)

theorem freeSum_root (I : Finset ℕ) (a : Weights) (x : Tree) :
    |form (freeSum I a) x| + (pair x root)^2 ≤ treeEdge I a * ‖x‖^2 := by
  rw [treeEdge,add_mul,one_mul]
  linarith [freeSum_bound I a x,proj_root (cones_sa I) (cones_sq I) (cones_root I) x]

theorem freeSum_unused {j : ℕ} (hj : j ∉ I) (a : Weights) (x : Tree) :
    |form (freeSum I a) x| + (pair x root)^2 + ‖sector j x‖^2 ≤ treeEdge I a * ‖x‖^2 := by
  have he : cones (insert j I) = sector j + cones I := by rw [cones,sum_insert hj,cones]
  have hh := proj_root (cones_sa _) (cones_sq _) (cones_root (insert j I)) x
  rw [he,form_add,proj_form (sector_sa j) (sector_sq j)] at hh
  rw [treeEdge,add_mul,one_mul]
  linarith [freeSum_bound I a x]

theorem treeWalk_root (a : Weights) (n : ℕ) (x : Tree) :
    |form (treeWalk a n) x| + (pair x root)^2 ≤ wall a n * ‖x‖^2 :=
  freeSum_root (range n) a x

theorem treeWalk_upper (a : Weights) (n : ℕ) : Upper (treeWalk a n) (wall a n) := by
  intro x
  exact (le_abs_self _).trans
    ((le_add_of_nonneg_right (sq_nonneg _)).trans (treeWalk_root a n x))

theorem treeWalk_norm (a : Weights) (n : ℕ) : ‖treeWalk a n‖ ≤ wall a n := by
  apply norm_of_forms (treeWalk_sa a n) (by linarith [wall_one a n]) (treeWalk_upper a n)
  intro x
  rw [neg_mul]
  exact (abs_le.mp ((le_add_of_nonneg_right (sq_nonneg _)).trans (treeWalk_root a n x))).1

theorem treeWalk_mean (hz : wall a n < z) :
    0 ≤ mean (Ring.inverse (gap z (treeWalk a n))) ∧
    mean (Ring.inverse (gap z (treeWalk a n))) ≤ 1 := by
  have hh := gap_lower (treeWalk_upper a n) z
  have hp := sub_pos.mpr hz
  refine ⟨mean_nonneg hh hp,mean_le_one hh hp ?_⟩
  intro x
  rw [form_gap]
  linarith [treeWalk_root a n x,le_abs_self (form (treeWalk a n) x),
    mul_le_mul_of_nonneg_right hz.le (sq_nonneg ‖x‖)]

end
end FixedCayley
