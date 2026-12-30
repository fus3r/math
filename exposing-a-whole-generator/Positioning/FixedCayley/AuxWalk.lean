import Positioning.FixedCayley.AuxReady
import Positioning.FixedCayley.Core
import Positioning.FixedCayley.FreeCurve

/-! The auxiliary scalar walk and the subcritical resolvent in each
of the two models. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {k n : ℕ} {u : ℝ}

def subRes (k : ℕ) (u : ℝ) (n : ℕ) : FieldOp (n+1) :=
  fun t i => inverse (gap (shiftedEdge k u n) (core u n t i))

def freeRes (k : ℕ) (u : ℝ) (n : ℕ) : TreeOp :=
  inverse (gap (shiftedEdge k u n) (treeCore u n))

def auxWalk (k : ℕ) (u : ℝ) (n : ℕ) : FieldOp (n+1) :=
  fun t i => curved k u n (core u n t i) (special n t i)

def freeAux (k : ℕ) (u : ℝ) (n : ℕ) : TreeOp := curved k u n (treeCore u n) (branch 0)

theorem subRes_sa (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (subRes k u n t i) := adj_inv (adj_gap (core_sa _ _ _ _) _)

theorem freeRes_sa (k : ℕ) (u : ℝ) (n : ℕ) :
    IsSelfAdjoint (freeRes k u n) := adj_inv (adj_gap (treeCore_sa _ _) _)

theorem auxWalk_sa (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :
    IsSelfAdjoint (auxWalk k u n t i) :=
  perturb_sa (core_sa u n t i) (special_sa n t i) (subRes_sa k u n t i) _ _

theorem freeAux_sa (k : ℕ) (u : ℝ) (n : ℕ) : IsSelfAdjoint (freeAux k u n) :=
  tree_perturb_sa (treeCore_sa u n) (branch_sa _) (freeRes_sa k u n) _ _

def SubGood (k : ℕ) (u : ℝ) (n : ℕ) (t : Draw (n+1)) (i : Index t.1) :=
  IsUnit (gap (shiftedEdge k u n) (core u n t i)) ∧ ‖subRes k u n t i‖ ≤ auxCap k

namespace Auxiliary
variable (h : Auxiliary k) (hu : |u| = light k) (hn : n ≤ k)
include h hu hn

theorem good : ∀ᶠ t in draws (n+1), ∀ i, SubGood k u n t i := by
  filter_upwards [core_norm h.rough h.two hu hn] with t ht i
  have hh := h.sub.deficit hu hn (upper_of_norm (ht i))
  have hp := h.sub.pos
  exact ⟨hh.unit (by positivity),(hh.inv_norm (by positivity)).trans h.bound⟩

theorem freeRes_norm : ‖freeRes k u n‖ ≤ auxCap k := by
  have ht := (upper_of_norm (treeCore_norm h.two hu n)).mono (le_add_of_nonneg_right h.sub.rough_pos.le)
  have hp := h.sub.pos
  exact ((h.sub.deficit hu hn ht).inv_norm (by positivity)).trans h.bound

theorem freeRes_mean : mean (freeRes k u n) = 1-displacement k := by
  have hh := (h.sub.window hu).green (I := indices n) (by rwa [indices_card])
  rw [indices_card] at hh
  rw [freeRes,treeCore_eq]
  exact hh

theorem subRes_away : Approx True (Away (n+1)) (subRes k u n) (freeRes k u n) := by
  have hh : barrier k n + roughError k ≤ shiftedEdge k u n - (displacement k)^2/4 := by
    linarith [h.sub.edge hu hn,h.sub.rough]
  have hp := h.sub.pos
  apply Approx.gap_inv (z := shiftedEdge k u n) (w := (displacement k)^2/4)
    (core_away u n).approx (away_language _) (core_sa u n) (treeCore_sa u n) (by positivity)
  · exact (upper_of_norm (treeCore_norm h.two hu n)).mono (by linarith [h.sub.rough_pos])
  · filter_upwards [core_norm h.rough h.two hu hn] with t ht i
    exact (upper_of_norm (ht i)).mono hh

theorem subRes_even : PairedEven (subRes k u n) (freeRes k u n) :=
  (h.subRes_away hu hn).mono fun _ hv => hv.1

theorem auxWalk_even : PairedEven (auxWalk k u n) (freeAux k u n) := by
  have he : PairedEven (core u n) (treeCore u n) :=
    ((core_away u n).mono fun _ hw => hw.1).approx
  have ho := special_odd n
  have h₁ : PairedEven (1 : FieldOp (n+1)) 1 := (Poly.one (even_language _).one).approx
  exact he.add (((h₁.smul (2*(1-displacement k))).sub
    ((ho.even (h.subRes_even hu hn)).odd ho)).smul (curvatureWeight k))

end Auxiliary

end
end FixedCayley
