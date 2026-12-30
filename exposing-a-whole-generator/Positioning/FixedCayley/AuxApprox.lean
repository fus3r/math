import Positioning.FixedCayley.PositiveTrace
import Positioning.FixedCayley.OldCost

/-! Selection of the finite word approximation to the second-order
term in the auxiliary Schur comparison. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u x c ε : ℝ} {Y : FieldOp (n+1)} {X : FieldOp n}

theorem Centered.select (h : Centered Y X) (hm : Mixing c) (he : 0 < ε)
    (hx : ∀ᶠ t in draws n, ∀ i, Upper (X t i) 0) :
    ∃ B, Controlled B c ∧ ∀ᶠ t in draws (n+1), ∀ i, Upper (Y t i - B t i) ε := by
  obtain ⟨B,hc,hb⟩ := Supported.choose h hm he
  refine ⟨B,hc,?_⟩
  have hh : ∀ᶠ t in draws (n+1), ∀ i, Upper (prior X t i) 0 :=
    tendsto_past.eventually (p := fun t => ∀ i, Upper (X t i) 0) hx
  filter_upwards [hh,hb] with t ht hu i y
  have hf := upper_of_norm (hu i) y
  rw [Pi.sub_apply,Pi.sub_apply,form_sub,form_sub] at hf
  rw [form_sub]
  linarith [ht i y]

def auxApprox (k : ℕ) (u : ℝ) (n : ℕ) (x : ℝ) : FieldOp (n+1+1) :=
  approxTerm (prior (special n)) (prior (subRes k u n)) (prior (auxC k u n x))
    (nextLetter (n+1)) u (curvatureWeight k) (beta u (1-displacement k)) (increment u+drift k)

theorem Auxiliary.unit (h : Auxiliary k) (hu : |u| = light k) : |u| ≤ unitSize k :=
  hu.le.trans (light_mag (by have := h.sub.large;omega))

theorem Auxiliary.select (h : Auxiliary k) (hu : |u| = light k) (hn : n ≤ k)
    (hx : auxWidth k ≤ x) (hcap : 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹)
    (hm : Mixing c) (he : 0 < ε) :
    ∃ B, Controlled B c ∧ ∀ᶠ t in draws (n+1+1), ∀ i,
      Upper (auxApprox k u n x t i - B t i) ε := by
  have hz := center_approx (special_odd n) (h.subRes_even hu hn) (h.c_even hu hn hx)
    u (curvatureWeight k) (beta u (1-displacement k)) (increment u+drift k)
  apply hz.select hm he
  rw [h.freeRes_mean hu hn,drift_eq h.two]
  filter_upwards [h.good hu hn] with t ht i
  exact h.scale.old_cost (h.unit hu) h.tpos.le (h.c_mean hu hn hx) (h.variance_mean hu hn hx hcap)
    (special_sa n t i) (subRes_sa k u n t i) (special_norm n t i) (ht i).2

end
end FixedCayley
