import Positioning.FixedCayley.AuxRank

/-! From the initial rank estimate to the all-vector curvature bound. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u c : ℝ}

namespace Auxiliary
variable (h : Auxiliary k) (hcap : 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹)
    (hm : Mixing c) (hc : 0 < c) (U : Budget k 14 c 4 loss)
include h hcap hm hc U

theorem gain (hu : |u| = light k) (hs : AuxSeed k u) (hn : n ≤ k) :
    ∀ᶠ t in draws (n+1), ∀ i, Upper (auxWalk k u n t i)
      (barrier k n+curvatureWeight k*displacement k) := by
  have hw := h.scale.wpos
  have seed : Band (auxRank k u) 1 (k+1) (2*auxWidth k) ((k:ℝ)^(-14:ℝ)) := by
    rintro (_|j) hj hj'
    · omega
    filter_upwards [hs j (by omega)] with t ht i
    have hp := mul_nonneg (Nat.cast_nonneg j) (toll_pos h.two hw).le
    have he : startWidth k ≤ auxWidth k := h.seed_width
    exact (fraction_anti (by linarith)).trans (ht i)
  have he := h.scheme hu hcap hm hc
  have hz := he.vanish U index_card (aux_discrete _ _) (by unfold total;linarith)
    seed (show 1 ≤ n+1 by omega) (by omega)
  have hu' := toll_le h.two hw (show n ≤ 2*k by omega)
  filter_upwards [hz] with t ht i
  have hh := ht i
  rw [auxRank] at hh
  exact (fraction_zero.mp hh).mono (by linarith [h.end_le hn])

theorem curve (hs : ∀ u, |u| = light k → AuxSeed k u) : CurveBound k := by
  intro u hu n hn
  have hh := (tendsto_reorder n).eventually (p := fun t => ∀ i,
    Upper (auxWalk k u n t i) (barrier k n+curvatureWeight k*displacement k))
    (h.gain hcap hm hc U hu (hs u hu) hn)
  filter_upwards [hh] with t ht i
  have he := ht i
  change Upper (curved k u n (core u n (reorder t) i) (special n (reorder t) i)) _ at he
  rw [core_reorder,special_reorder] at he
  exact he

end Auxiliary

end
end FixedCayley
