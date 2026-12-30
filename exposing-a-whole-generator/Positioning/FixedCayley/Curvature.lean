import Positioning.FixedCayley.SharpTest
import Positioning.FixedCayley.Slack

/-! A scalar perturbed walk encodes the curvature estimate. The second
resolvent has a displaced parameter, while the leading term H is still
tested at the original edge. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A H R : Op E} {r s v T Δ e w a z g b x δ : ℝ}

def bend (A R : Op E) (t : ℝ) := (2*t) • (1 : Op E) - A*R*A
def perturb (H A R : Op E) (t v : ℝ) := H + v • bend A R t

theorem bend_sa (hA : IsSelfAdjoint A) (hR : IsSelfAdjoint R) (t : ℝ) :
    IsSelfAdjoint (bend A R t) :=
  ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _)).sub (sa_sandwich hA hR)

theorem perturb_sa (hH : IsSelfAdjoint H) (hA : IsSelfAdjoint A) (hR : IsSelfAdjoint R)
    (t v : ℝ) : IsSelfAdjoint (perturb H A R t v) :=
  hH.add ((IsSelfAdjoint.all _).smul (bend_sa hA hR _))

theorem curvature_lower (hv : 0 < v) (hd : δ ≤ r^2) (hA : IsSelfAdjoint A)
    (hb : Upper (perturb H A R (1-δ) v) (b+v*δ)) (u : E) :
    v*((2-3*r^2)*‖u‖^2 - pair (A u) (R (A u))) ≤ form (gap b H) u := by
  have hh := hb u
  rw [perturb,form_add,form_smul,bend,form_sub,form_smul,form_one,form_sandwich hA,
    form_pair R,pair_comm (R _)] at hh
  rw [form_gap]
  linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ v*‖u‖^2)]

theorem positive_half (h : SharpScale r s v T Δ e w) (hH : IsSelfAdjoint H)
    (hA : IsSelfAdjoint A) (hn : ‖A‖ ≤ 2) (hb : Upper H (b+Δ))
    (hw : 0 ≤ w) (hx : w ≤ x) (hx' : x ≤ e) (he : w+Δ ≤ e)
    (hz : b+e ≤ z) (hi : IsUnit (gap z H)) (hR : 2*‖inverse (gap z H)‖ ≤ T)
    (ha : 0 ≤ a) (ha' : a ≤ r*s) (hg : 1-r^2 ≤ g) (hg' : g ≤ 1) (hd : δ ≤ r^2)
    (h₁ : Upper (H+s • A) (b+increment s+Δ))
    (h₂ : Upper (perturb H A (inverse (gap z H)) (1-δ) v) (b+v*δ)) :
    Lower (clip hH (b+x) w - insertOp A g a) (w/2) := by
  intro u
  let D := spare hH b x w
  let Y := inverse (gap z H) (A u)
  have hy : ‖Y‖ ≤ T*‖u‖ := by
    refine ((inverse (gap z H)).le_opNorm _).trans ?_
    have hu := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans (by
      linarith [mul_le_mul_of_nonneg_right hR (norm_nonneg u)])
  have hD : Lower D 0 := spare_nonneg hH _ _ w
  have h₀ := spare_ge hH b hx
  have hm : form D Y ≤ pair (A u) Y := spare_inverse hH hb hw hx' he hz hi _
  have hh : ∀ y, s*form A y ≤ form (gap b H) y + (2*s^2+Δ)*‖y‖^2 := by
    intro y
    have hu := h₁ y
    rw [form_add,form_smul] at hu
    rw [form_gap]
    linarith [mul_le_mul_of_nonneg_right (increment_le s) (sq_nonneg ‖y‖)]
  have htest := heavy_rescale h ha ha' hA (gap_sa hH b) hn hD h₀
    (spare_error hH hb hw hx hx' he) hh hy hm
  have hcost := h.finish ha ha' hg hg' (sq_nonneg ‖u‖)
    (by simpa only [zero_mul] using hD u : 0 ≤ form D u) htest
    (scaled_cross (spare_sa hH _ _ _) hD h.rpos h.small a u Y hm)
    ((curvature_lower h.vpos hd hA h₂ u).trans (h₀ u))
  unfold D spare at hcost
  rw [form_sub _ _ _,form_smul _ (1 : Op E),form_one] at hcost
  rw [form_sub,insertOp,form_sub,form_smul,form_smul,form_one]
  linarith

theorem beta_neg (a g : ℝ) : beta (-a) g = beta a g := by
  simp only [beta,ratio,mul_neg,neg_sq,neg_div,neg_mul,neg_neg]

theorem positive_both (h : SharpScale r s v T Δ e w) (hH : IsSelfAdjoint H)
    (hA : IsSelfAdjoint A) (hn : ‖A‖ ≤ 2) (hb : Upper H (b+Δ))
    (hw : 0 ≤ w) (hx : w ≤ x) (hx' : x ≤ e) (he : w+Δ ≤ e)
    (hz : b+e ≤ z) (hi : IsUnit (gap z H)) (hR : 2*‖inverse (gap z H)‖ ≤ T)
    (ha : |a| ≤ r*s) (hg : 1-r^2 ≤ g) (hg' : g ≤ 1) (hd : δ ≤ r^2)
    (h₁ : Upper (H+s • A) (b+increment s+Δ))
    (h₁' : Upper (H+(-s) • A) (b+increment (-s)+Δ))
    (h₂ : Upper (perturb H A (inverse (gap z H)) (1-δ) v) (b+v*δ)) :
    Lower (clip hH (b+x) w - insertOp A g a) (w/2) := by
  rcases le_total 0 a with ha₀|ha₀
  · exact positive_half h hH hA hn hb hw hx hx' he hz hi hR ha₀
      ((le_abs_self a).trans ha) hg hg' hd h₁ h₂
  rw [neg_smul,← smul_neg,show increment (-s) = increment s by simp [increment]] at h₁'
  have ht := positive_half h hH hA.neg ((norm_neg _).le.trans hn) hb hw hx hx' he hz hi hR
    (neg_nonneg.mpr ha₀) ((neg_le_abs _).trans ha) hg hg' hd h₁' (by
      simpa only [perturb,bend,neg_mul,mul_neg,neg_neg] using h₂)
  simpa only [insertOp,neg_smul,smul_neg,neg_neg,beta_neg] using ht

end
end FixedCayley
