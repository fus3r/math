import Positioning.FixedCayley.Seed
import Positioning.FixedCayley.WalkStep

/-! Move the incoming independent variable to the first position.
The permutation is deterministic and identical for all blocks. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n s k : ℕ} {a : Weights} {y δ : ℝ}

def prepend (y : ℝ) (a : Weights) : Weights
  | 0 => y
  | i+1 => a i

theorem prepend_mass (y : ℝ) (a : Weights) (n : ℕ) :
    mass (prepend y a) (n+1) = mass a n + |y| := by
  simp only [mass,sum_range_succ',prepend]

theorem prepend_wall (y : ℝ) (a : Weights) (n : ℕ) :
    wall (prepend y a) (n+1) = wall a n + increment y := by
  simp only [wall,sum_range_succ',prepend,add_assoc]

theorem Path.prepend (h : Path k s a) (hs : s+1 ≤ k) (hm : mass a s + |y| ≤ 1/8) :
    Path k (s+1) (FixedCayley.prepend y a) := by
  refine ⟨hs,(prepend_mass _ _ _).le.trans hm,?_⟩
  rintro (_|i) hi
  · omega
  · exact h.weights i (by omega)

def rotate (n : ℕ) := (finRotate (n+1)).symm

@[simp] theorem rotate_zero (n : ℕ) : rotate n 0 = Fin.last n :=
  (finRotate _).symm_apply_eq.mpr finRotate_last.symm

@[simp] theorem rotate_succ (j : Fin n) : rotate n j.succ = j.castSucc :=
  (finRotate _).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm

def reorder (t : Draw (n+1)) : Draw (n+1) := pick (rotate n) t
theorem tendsto_reorder (n : ℕ) : Tendsto (@reorder n) (draws (n+1)) (draws (n+1)) :=
  tendsto_pick (rotate n).injective

theorem reorder_first (t : Draw (n+1)) : (reorder t).2 0 = lastDraw t := by
  change t.2 (rotate n 0) = _
  rw [rotate_zero]; rfl

theorem reorder_succ (t : Draw (n+1)) (j : Fin n) :
    (reorder t).2 j.succ = (past t).2 j := by
  change t.2 (rotate n j.succ) = _
  rw [rotate_succ]; rfl

theorem reorder_op (y : ℝ) (a : Weights) (t : Draw (n+1)) (i : Index t.1) :
    H (prepend y a) (reorder t) i = prior (pathOp a n) t i + y • nextLetter n t i := by
  let G := (block t.1 i).rep
  change walk G (t.2 ∘ rotate n) (prepend y a) =
    walk G (history (Nat.le_succ n) t.2) a + y • letter G (lastDraw t)
  rw [walk,Fin.sum_univ_succ,add_comm (walk G _ a)]
  simp only [Function.comp_apply,rotate_zero,rotate_succ,Fin.val_zero,Fin.val_succ,prepend]
  rfl

def HeavyBound (a : Weights) (n : ℕ) (y δ : ℝ) : Prop :=
  ∀ᶠ t in draws (n+1), ∀ i, Upper (prior (pathOp a n) t i + y • nextLetter n t i)
    (wall a n + increment y + δ)

theorem heavy_bound (h : WalkBound (prepend y a) (n+1) δ) : HeavyBound a n y δ := by
  have he := (tendsto_reorder n).eventually
    (p := fun t => ∀ i, Upper (H (prepend y a) t i) (wall (prepend y a) (n+1) + δ)) h
  filter_upwards [he] with t ht i
  rw [← reorder_op,← prepend_wall]
  exact ht i

end
end FixedCayley
