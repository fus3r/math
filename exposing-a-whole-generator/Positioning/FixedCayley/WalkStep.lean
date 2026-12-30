import Positioning.FixedCayley.Bulk
import Positioning.FixedCayley.FreeBound
import Positioning.FixedCayley.Coupling

/-! The scalar one-step comparison now uses only the one-word mixing
input and the actual positivity test. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {a : Weights} {n : ℕ} {u w x ℓ c g : ℝ}

def walkGreen (a : Weights) (n : ℕ) (x : ℝ) :=
  mean (inverse (gap (wall a n + x) (treeWalk a n)))

theorem walkGreen_bounds (a : Weights) (n : ℕ) (hx : 0 < x) :
    0 ≤ walkGreen a n x ∧ walkGreen a n x ≤ 1 :=
  treeWalk_mean (lt_add_of_pos_right _ hx)

def PositiveStep (a : Weights) (n : ℕ) (x w : ℝ) : Prop :=
  Bulk (clipped (pathOp_sa a n) (wall a n + x) w) (a n) (walkGreen a n x) w

theorem scalar_step (hm : Mixing c) (hu : |a n| ≤ 1/8) (hw : 0 < w)
    (hx : w ≤ x) (hl : 0 < ℓ) (hp : PositiveStep a n x w) : Move a n x w ℓ c := by
  have hc : Coupled (pathOp a n) (treeWalk a n) := (poly_walk _ _).approx
  have hg := walkGreen_bounds a n (hw.trans_le hx)
  have he : Upper (treeWalk a n) (wall a n + x - w) := by
    intro y
    exact (treeWalk_upper a n y).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hf := hc.clipped_inverse (pathOp_sa a n) (treeWalk_sa a n) hw he
  exact bulk_move hw hl hm hu hf hg.1 hg.2 hp

theorem simple_positive (a : Weights) (n : ℕ) (hw : 0 < w) (hx : w ≤ x)
    (hu : 4*|a n| ≤ w) : PositiveStep a n x w := by
  have hg := (walkGreen_bounds a n (hw.trans_le hx)).1
  intro b hb
  apply Eventually.of_forall
  intro t i v
  have he := clip_width (pathOp_sa a n (past t) i) (wall a n + x) w v
  have hs := upper_of_norm (norm_scaled (next_norm n t i) b) v
  have hpos := beta_nonneg hg b
  rw [form_sub,freshTerm,insertOp,form_sub,form_smul (beta _ _),form_one]
  change _ ≤ form (clip (pathOp_sa a n (past t) i) (wall a n+x) w) v - _
  linarith! [mul_le_mul_of_nonneg_right (show |b| * 2 ≤ w/2 by linarith) (sq_nonneg ‖v‖),
    mul_nonneg hpos (sq_nonneg ‖v‖)]

end
end FixedCayley
