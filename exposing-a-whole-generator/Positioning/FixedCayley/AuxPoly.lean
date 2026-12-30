import Positioning.FixedCayley.Truncation
import Positioning.FixedCayley.Tail

/-! A pair of simultaneous word polynomials approximating K + 4I. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u : ℝ}

def auxPoly (k : ℕ) (u : ℝ) (n : ℕ) : FieldOp (n+1) :=
  core u n + curvatureWeight k • ((2*(1-displacement k)) • 1 -
    special n * truncation (core u n) (shiftedEdge k u n) k * special n) + (4:ℝ) • 1

def freePoly (k : ℕ) (u : ℝ) (n : ℕ) : TreeOp :=
  perturb (treeCore u n) (branch 0) (truncation (treeCore u n) (shiftedEdge k u n) k)
    (1-displacement k) (curvatureWeight k) + (4:ℝ) • (1 : TreeOp)

theorem auxPoly_apply (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    auxPoly k u n t i =
      perturb (core u n t i) (special n t i) (truncation (core u n t i) (shiftedEdge k u n) k)
        (1-displacement k) (curvatureWeight k) + (4:ℝ) • (1 : Op (Space t.1 i)) := by
  simp only [auxPoly,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,Pi.one_apply,
    truncation_apply,perturb,bend]

theorem auxPoly_sa (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (auxPoly k u n t i) := by
  rw [auxPoly_apply]
  exact (perturb_sa (core_sa _ _ _ _) (special_sa _ _ _)
    (truncation_sa (core_sa _ _ _ _) _ _).1 _ _).add (real_adj (.one _) _)

theorem special_expansion (n : ℕ) : Expansion 1 2 (special n) (branch 0) := by
  induction n with
  | zero =>
    rw [special_eq]
    simpa only [nextLetter_eq] using Expansion.next 0
  | succ n ih => exact ih.lift

theorem Auxiliary.manage (h : Auxiliary k) (hu : |u| = light k) (hn : n ≤ k) :
    Manageable k (auxPoly k u n) (freePoly k u n) := by
  have hk := h.sub.large
  have hp := prepend_path h.two hu (by norm_num : |(0:ℝ)| ≤ 1/16)
  have he : Expansion 1 (k:ℝ) (core u n) (treeCore u n) :=
    (Expansion.walk _ _).mono le_rfl (hp.mass_bound hk (by omega) (by omega))
  have hr := he.truncation (h.shifted_lower hu hn) k
  have ha := special_expansion n
  let d := 1+k+1
  have hc : Expansion d 2 ((2*(1-displacement k)) • (1 : FieldOp (n+1)))
      ((2*(1-displacement k)) • (1 : TreeOp)) := by
    refine ((Expansion.one _ _).smul _).mono le_rfl ?_
    rw [abs_of_nonneg (by linarith [h.tpos])]
    linarith [h.tle]
  have hb := hc.sub ((ha.mul hr).mul ha)
  have hv := (hb.smul (curvatureWeight k)).mono le_rfl (b := 2+2*(1+(k:ℝ))^k*2) (by
    rw [abs_of_pos h.scale.vpos];exact mul_le_of_le_one_left hb.nonneg h.scale.vsmall)
  have hf := ((Expansion.one (n+1) d).smul 4).mono le_rfl (b := 4) (by norm_num)
  refine (((he.mono (show 1 ≤ d by unfold d;omega) le_rfl).add hv).add hf).mono ?_ (aux_mass hk)
  unfold d
  have he' : k^2 ≤ k^4 := Nat.pow_le_pow_right (by omega) (by decide)
  nlinarith

end
end FixedCayley
