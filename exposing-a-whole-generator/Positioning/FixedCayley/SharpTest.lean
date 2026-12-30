import Positioning.FixedCayley.SharpCost

/-! Test the heavy upper edge on x+sY. The vector Y will be a
subcritical resolvent applied to the distinguished letter at x. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A D D₀ : Op E} {r s v T Δ e w a z : ℝ} {x Y : E}

omit [FiniteDimensional ℂ E] in
theorem mixed_error (h : ‖D₀-D‖ ≤ e) (hy : ‖Y‖ ≤ T*‖x‖) :
    pair (D₀ x) Y ≤ pair (D x) Y + e*T*‖x‖^2 := by
  have hh := (le_abs_self _).trans (bilinear_bound (D₀-D) x Y)
  rw [sub_apply,pair_sub_left] at hh
  have he := mul_le_mul (mul_le_mul_of_nonneg_right h (norm_nonneg x)) hy (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans h) (norm_nonneg _))
  linarith

theorem heavy_test (h : SharpScale r s v T Δ e w) (hA : IsSelfAdjoint A)
    (h₀ : IsSelfAdjoint D₀) (hn : ‖A‖ ≤ 2)
    (hd : ∀ y, form D₀ y ≤ form D y) (he : ‖D₀-D‖ ≤ e)
    (hh : ∀ y, s*form A y ≤ form D₀ y + (2*s^2+Δ)*‖y‖^2)
    (hy : ‖Y‖ ≤ T*‖x‖) (hm : form D Y ≤ pair (A x) Y) :
    s*form A x ≤ form D x + 2*s*pair (D x) Y - s^2*pair (A x) Y +
      ((2*s^2+Δ)*(1+3*r^2) + 2*s^3*T^2 + 2*s*e*T)*‖x‖^2 := by
  have hs := h.spos
  have hp := h.rough
  have hb := hh (x+s • Y)
  rw [form_plus hA,form_plus h₀,form_rsmul,form_rsmul,pair_smul_right,pair_smul_right] at hb
  have hu : -form A Y ≤ 2*T^2*‖x‖^2 := by
    have hu := (neg_le_abs _).trans (form_bound A Y)
    have ht := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [mul_pow] at ht
    linarith [mul_le_mul_of_nonneg_right hn (sq_nonneg ‖Y‖)]
  have hw := norm_step_sq hs hy h.norm_factor
  linarith only [hb,hd x,mul_le_mul_of_nonneg_left ((hd Y).trans hm) (sq_nonneg s),
    mul_le_mul_of_nonneg_left (mixed_error he hy) hs.le,
    mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ s^3),
    mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*s^2+Δ)]

theorem heavy_rescale (h : SharpScale r s v T Δ e w) (ha : 0 ≤ a) (ha' : a ≤ r*s)
    (hA : IsSelfAdjoint A) (h₀ : IsSelfAdjoint D₀) (hn : ‖A‖ ≤ 2)
    (hD : Lower D 0) (hd : ∀ y, form D₀ y ≤ form D y) (he : ‖D₀-D‖ ≤ e)
    (hh : ∀ y, s*form A y ≤ form D₀ y + (2*s^2+Δ)*‖y‖^2)
    (hy : ‖Y‖ ≤ T*‖x‖) (hm : form D Y ≤ pair (A x) Y) :
    a*form A x ≤ r*form D x + 2*a*pair (D x) Y - a*s*pair (A x) Y +
      (2*a*s + 10*r^3*s^2 + 4*r*Δ)*‖x‖^2 := by
  have hs := h.spos
  have hb := heavy_test h hA h₀ hn hd he hh hy hm
  have hu := mul_le_mul_of_nonneg_left hb (div_nonneg ha hs.le)
  have heq : a/s*s = a := div_mul_cancel₀ _ hs.ne'
  have hv : a/s ≤ r := (div_le_iff₀ hs).mpr ha'
  have h₁ := mul_le_mul_of_nonneg_right hv (show 0 ≤ form D x by linarith [hD x])
  have h₂ := mul_le_mul_of_nonneg_right (h.remainder_cost ha ha') (sq_nonneg ‖x‖)
  linarith only [hu,h₁,h₂,congrArg (fun q => q*form A x) heq,
    congrArg (fun q => q*pair (D x) Y) heq,congrArg (fun q => q*s*pair (A x) Y) heq]

end
end FixedCayley
