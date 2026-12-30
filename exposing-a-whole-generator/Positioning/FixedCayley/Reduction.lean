import Positioning.FixedCayley.AuxSeed

/-! Reduction of the bound in Theorem 1 of the accompanying paper
to the short-word trace bound and conditional mixing.
Both inputs are supplied in `Main.lean`. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {c : ℝ}

theorem curve_bound (ht : Short) (hm : Mixing c) (hc : 0 < c) :
    ∀ᶠ k in atTop, CurveBound k := by
  filter_upwards [auxiliary ht hm hc,eventually_ready ht hc,tail_bound,extra_cap]
    with k h hr hb he
  obtain ⟨_,hs,⟨U⟩⟩ := hr
  exact h.curve he hm hc U fun _ hu => h.seed hb hu hs

theorem fixed_of_words (ht : Short) (hm : Mixing c) (hc : 0 < c) : FixedAudit.Target :=
  fixed_of_curve ht hm hc (curve_bound ht hm hc)

end
end FixedCayley
