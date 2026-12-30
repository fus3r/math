import Positioning.FixedCayley.Orbit

/-! The correlation of the centered projection is exactly the excess
Hilbert-Schmidt cost over the uniform mean. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
variable {G : Type} [Group G]

namespace Block
variable (W : Block G) {P : Op W.E}

def density (P : Op W.E) := (tr P).re / W.dim
def centered (P : Op W.E) := P - W.density P • (1 : Op W.E)

theorem density_mul (P : Op W.E) : W.density P * W.dim = (tr P).re :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr W.dim_pos.ne')

theorem density_nonneg (h : IsStarProjection P) : 0 ≤ W.density P := by
  have he := hs2_nonneg P
  rw [hs2,h.isSelfAdjoint.star_eq,h.isIdempotentElem.eq] at he
  exact div_nonneg he (Nat.cast_nonneg _)

theorem centered_tr (h : IsStarProjection P) : tr (W.centered P) = 0 := by
  have hr : ((tr P).re:ℂ) = tr P :=
    Complex.conj_eq_iff_re.mp ((tr_star P).symm.trans (congrArg tr h.isSelfAdjoint.star_eq))
  rw [centered,tr_sub,tr_rsmul,tr_one]
  change tr P - (W.density P:ℂ) * (W.dim:ℂ) = 0
  rw [← Complex.ofReal_natCast,← Complex.ofReal_mul,W.density_mul,hr,sub_self]

theorem orbit_centered (P : Op W.E) (g : G) :
    W.orbit (W.centered P) g = W.orbit P g - W.density P • 1 := by
  rw [centered,orbit,mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,
    W.action_cancel,orbit]

theorem sandwich_cost (h : IsStarProjection P) (g : G) :
    hs2 (P * W.action g * P) = (tr (P * W.orbit P g)).re := by
  rw [← hs2_star,hs2,star_star,star_mul,star_mul,h.isSelfAdjoint.star_eq,W.action_star]
  have hi := h.isIdempotentElem.eq
  rw [← mul_assoc,← mul_assoc, mul_assoc (P * W.action g) P P,hi,tr_cycle,
    ← mul_assoc,← mul_assoc,hi,orbit]
  simp only [mul_assoc]

theorem kernel_cost (h : IsStarProjection P) (g : G) :
    (W.kernel (W.centered P) g).re =
      hs2 (P * W.action g * P) - W.density P * (tr P).re := by
  have ha : IsSelfAdjoint (W.centered P) :=
    h.isSelfAdjoint.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  rw [kernel,ha.star_eq,centered,sub_mul,smul_mul_assoc,one_mul,tr_sub,tr_rsmul,
    W.orbit_tr,← centered,W.centered_tr h,mul_zero,sub_zero,W.orbit_centered,
    mul_sub,mul_smul_comm,mul_one,tr_sub,Complex.sub_re,tr_rsmul,Complex.re_ofReal_mul,
    W.sandwich_cost h]

theorem centered_le (h : IsStarProjection P) :
    (W.kernel (W.centered P) 1).re ≤ (tr P).re := by
  rw [W.kernel_cost h,map_one,mul_one,h.isIdempotentElem.eq,hs2,
    h.isSelfAdjoint.star_eq,h.isIdempotentElem.eq]
  apply sub_le_self
  rw [← W.density_mul P]
  have := W.density_nonneg h
  positivity
end Block

end
end FixedCayley
