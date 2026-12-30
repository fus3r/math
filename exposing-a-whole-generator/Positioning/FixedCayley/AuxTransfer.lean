import Positioning.FixedCayley.AuxDelta

/-! Conditional rank transfer for the scalar auxiliary walk. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ} {u x c : ℝ}

theorem auxDelta_shift (hk : 2 ≤ k) (hu : |u| = light k)
    (n : ℕ) (x : ℝ) (t : Draw (n+1+1)) (i : Index t.1) :
    Upper (auxWalk k u (n+1) t i - (prior (auxWalk k u n) t i + auxDelta k u n t i))
      (auxLevel k (n+1)+x - (auxLevel k n+x)) := by
  intro y
  change form (_ - (_ + (_ - _ - (increment u+drift k) • (1 : Op (Space t.1 i))))) y ≤ _
  rw [auxLevel_step,increment_light hk hu,form_sub,form_add,form_sub,form_sub,form_smul,form_one]
  linarith

theorem Auxiliary.transfer (h : Auxiliary k) (hu : |u| = light k) (hn : n < k)
    (hx : auxWidth k ≤ x) (hcap : 4*(auxCap k)^2 ≤ (√(auxWidth k))⁻¹)
    (hm : Mixing c) :
    Transfer (auxWalk k u n) (auxWalk k u (n+1)) (auxLevel k n+x) (auxLevel k (n+1)+x)
      (auxWidth k) (toll k (auxWidth k)) c := by
  have ht := toll_pos h.two h.scale.wpos
  obtain ⟨B,hc,hb⟩ := h.select hu hn.le hx hcap hm (ε := toll k (auxWidth k)/4) (by positivity)
  apply transfer_of_test (W := auxDelta k u n) (auxWalk_sa k u n) h.scale.wpos ht hc
  filter_upwards [h.data hu hn,hb] with t hd he i
  have hw := clip_width (auxWalk_sa k u n (past t) i) (auxLevel k n+x) (auxWidth k)
  refine ⟨auxDelta_sa _ _ _ _ _,auxDelta_shift h.two hu _ _ _ _,?_,?_⟩
  · rw [auxDelta_eq]
    exact (hd i).lower hw
  · let D := prior (clipped (auxWalk_sa k u n) (auxLevel k n+x) (auxWidth k)) t i
    have hf : ‖correction D (auxDelta k u n t i) - auxApprox k u n x t i‖ ≤
        toll k (auxWidth k)/4 := by
      rw [auxDelta_eq,show toll k (auxWidth k)/4 = auxWidth k*unitSize k^2/8 by
        rw [unitSize_sq h.two,toll];ring]
      exact (hd i).correction_error (D := D) hw
    intro y
    have h₁ := upper_of_norm hf y
    have h₂ := he i y
    change form (correction D (auxDelta k u n t i) - B t i) y ≤ _
    rw [form_sub] at h₁ h₂ ⊢
    linarith

end
end FixedCayley
