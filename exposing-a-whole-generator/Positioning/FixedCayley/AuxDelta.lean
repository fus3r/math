import Positioning.FixedCayley.DeltaCorrection
import Positioning.FixedCayley.AuxApprox

/-! Identification of the change in the actual auxiliary walk on the
simultaneous event for two neighbouring subcritical resolvents. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {k n : ℕ} {u : ℝ}

def auxDelta (k : ℕ) (u : ℝ) (n : ℕ) : FieldOp (n+1+1) :=
  auxWalk k u (n+1) - prior (auxWalk k u n) - (increment u+drift k) • 1

theorem auxDelta_sa (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1+1)) (i : Index t.1) :
    IsSelfAdjoint (auxDelta k u n t i) :=
  ((auxWalk_sa k u (n+1) t i).sub (auxWalk_sa k u n (past t) i)).sub
    (real_adj (.one _) _)

theorem auxDelta_eq (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1+1)) (i : Index t.1) :
    auxDelta k u n t i = deltaOp (prior (special n) t i) (prior (subRes k u n) t i)
      (subRes k u (n+1) t i) (nextLetter (n+1) t i) u (curvatureWeight k)
      (increment u+drift k) := by
  change perturb (core u (n+1) t i) (special (n+1) t i) (subRes k u (n+1) t i) (1-displacement k) (curvatureWeight k) -
    perturb (prior (core u n) t i) (prior (special n) t i) (prior (subRes k u n) t i) (1-displacement k) (curvatureWeight k) -
    (increment u+drift k) • 1 = _
  rw [core_step,special_step]
  simp only [Pi.add_apply,Pi.smul_apply,perturb,bend,deltaOp,mul_sub,sub_mul,smul_sub]
  abel

theorem shifted_step (k : ℕ) (u : ℝ) (n : ℕ) :
    shiftedEdge k u (n+1) = shiftedEdge k u n + beta u (1-displacement k) := by
  rw [shiftedEdge,shiftedEdge,edgeAt,edgeAt,Nat.cast_succ];ring

theorem inverse_diff_rev {R : Type} [Ring R] {X Y : R} (hX : IsUnit X) (hY : IsUnit Y) :
    inverse Y - inverse X = inverse X * (X-Y) * inverse Y := by
  rw [← neg_sub,inverse_diff hX hY,← neg_mul,← mul_neg,neg_sub]

theorem subRes_step {t : Draw (n+1+1)} {i : Index t.1}
    (ho : SubGood k u n (past t) i) (hn : SubGood k u (n+1) t i) :
    subRes k u (n+1) t i - prior (subRes k u n) t i =
      prior (subRes k u n) t i * (u • nextLetter (n+1) t i - beta u (1-displacement k) • 1) *
        subRes k u (n+1) t i := by
  have he : gap (shiftedEdge k u n) (prior (core u n) t i) -
      gap (shiftedEdge k u (n+1)) (core u (n+1) t i) =
      u • nextLetter (n+1) t i - beta u (1-displacement k) • 1 := by
    rw [core_step,shifted_step]
    simp only [Pi.add_apply,Pi.smul_apply,gap,add_smul]
    abel
  rw [← he]
  exact inverse_diff_rev (R := Op (Space t.1 i)) ho.1 hn.1

namespace Auxiliary
variable (h : Auxiliary k) (hu : |u| = light k)
include h hu

theorem inc_le : increment u ≤ 2*unitSize k^2 := by
  have he := sq_le_sq.mpr ((h.unit hu).trans (le_abs_self _))
  linarith [increment_le u]

theorem data (hn : n < k) :
    ∀ᶠ t in draws (n+1+1), ∀ i, DeltaData (prior (special n) t i) (prior (subRes k u n) t i)
      (subRes k u (n+1) t i) (nextLetter (n+1) t i) (unitSize k) (auxCap k) u
      (curvatureWeight k) (beta u (1-displacement k)) (increment u+drift k)
      (auxWidth k) := by
  have hp := tendsto_past.eventually (p := fun t => ∀ i, SubGood k u n t i) (h.good hu hn.le)
  filter_upwards [hp,h.good hu hn] with t ho he i
  refine ⟨h.scale,h.unit hu,next_norm _ _ _,special_norm _ _ _,?_,(ho i).2,(he i).2,?_,?_,
    subRes_step (ho i) (he i),h.scale.nsmall,h.scale.cap⟩
  · rw [abs_of_nonneg (add_nonneg (increment_nonneg _) h.drift_pos.le),drift_eq h.two]
    linarith [h.inc_le hu,mul_le_mul_of_nonneg_right h.scale.small (sq_nonneg (unitSize k))]
  · exact (norm_scaled (next_norm _ _ _) u).trans (by linarith [h.unit hu])
  · rw [abs_of_nonneg (beta_nonneg h.tpos.le _)]
    exact (beta_le_increment h.tpos.le h.tle _).trans (h.inc_le hu)

end Auxiliary

end
end FixedCayley
