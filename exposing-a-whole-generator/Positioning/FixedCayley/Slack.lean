import Positioning.FixedCayley.SharpCost

/-! The clipping width is set aside, half for approximation errors and
half for the final lower bound. The remaining operator
dominates the edge deficit, and stays below the subcritical deficit. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Op E} {b z Δ x w e T : ℝ}

def spare (h : IsSelfAdjoint H) (b x w : ℝ) :=
  clip h (b+x) w - w • (1 : Op E)

theorem spare_sa (h : IsSelfAdjoint H) (b x w : ℝ) : IsSelfAdjoint (spare h b x w) :=
  (clip_sa h _ _).sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))

theorem spare_nonneg (h : IsSelfAdjoint H) (b x w : ℝ) :
    Lower (spare h b x w) 0 := by
  intro u
  rw [spare,form_sub,form_smul,form_one]
  linarith [clip_width h (b+x) w u]

theorem spare_ge (h : IsSelfAdjoint H) (b : ℝ) (hx : w ≤ x) (u : E) :
    form (gap b H) u ≤ form (spare h b x w) u := by
  have hh := clip_gap h (b+x) w u
  rw [form_gap] at hh
  rw [form_gap,spare,form_sub,form_smul,form_one]
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖u‖)]

theorem spare_le (h : IsSelfAdjoint H) (hH : Upper H (b+Δ)) (hw : 0 ≤ w) (hx : x ≤ e)
    (he : w+Δ ≤ e) (u : E) : form (spare h b x w) u ≤ form (gap (b+e) H) u := by
  have hc : form (clip h (b+x) w) u ≤ form (gap (b+e) H) u := by
    rw [clip,gap_diag h]
    apply diag_mono
    intro i
    exact max_le (by linarith [eigen_le h hH i]) (by linarith)
  rw [spare,form_sub,form_smul,form_one]
  linarith [mul_nonneg hw (sq_nonneg ‖u‖)]

theorem spare_error (h : IsSelfAdjoint H) (hH : Upper H (b+Δ)) (hw : 0 ≤ w)
    (hx : w ≤ x) (hx' : x ≤ e) (he : w+Δ ≤ e) :
    ‖gap b H - spare h b x w‖ ≤ e := by
  have he' : 0 ≤ e := by linarith
  apply norm_of_forms ((gap_sa h b).sub (spare_sa h b x w)) he'
  · intro u
    rw [form_sub]
    linarith [spare_ge h b hx u,mul_nonneg he' (sq_nonneg ‖u‖)]
  · intro u
    have hu := spare_le h hH hw hx' he u
    rw [form_gap] at hu
    rw [form_sub,form_gap]
    linarith

theorem spare_inverse (h : IsSelfAdjoint H) (hH : Upper H (b+Δ)) (hw : 0 ≤ w)
    (hx : x ≤ e) (he : w+Δ ≤ e) (hz : b+e ≤ z) (hi : IsUnit (gap z H)) (u : E) :
    form (spare h b x w) (inverse (gap z H) u) ≤ pair u (inverse (gap z H) u) := by
  have hh : ∀ y, form (spare h b x w) y ≤ form (gap z H) y := by
    intro y
    refine (spare_le h hH hw hx he _).trans ?_
    rw [form_gap,form_gap]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hz (sq_nonneg _)) le_rfl
  have hh' := hh (inverse (gap z H) u)
  rw [form_pair (gap _ _),unit_apply_inverse hi] at hh'
  exact hh'

end
end FixedCayley
