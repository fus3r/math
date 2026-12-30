import Positioning.FixedCayley.Kernel

/-! A correlation function of Hilbert-Schmidt vectors gives a
positive convolution. The mean-zero hypothesis is on the orbit. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace

variable {E G : Type} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : G → Op E} {k : G → ℂ}

structure GramLaw (Y : G → Op E) (k : G → ℂ) : Prop where
  center : ∑ g, Y g = 0
  pair : ∀ g h, tr (star (Y g) * Y h) = k (g⁻¹*h)

namespace GramLaw

variable (h : GramLaw Y k)
include h

theorem mean_zero : ∑ g, k g = 0 := by
  have he (g : G) : k g = tr (star (Y 1) * Y g) := by simpa using (h.pair 1 g).symm
  simp_rw [he,← tr_sum,← Finset.mul_sum,h.center,mul_zero,tr_zero]

theorem norm (g : G) : hs2 (Y g) = (k 1).re := by
  rw [hs2,h.pair,inv_mul_cancel]

theorem nonneg : 0 ≤ (k 1).re := (hs2_nonneg _).trans_eq (h.norm 1)

def synthesis (Y : G → Op E) (x : RegularSpace G) : Op E := ∑ g, x g • Y g⁻¹

theorem inner_conv (x y : RegularSpace G) :
    ⟪x,convolution k y⟫_ℂ = tr (star (synthesis Y x) * synthesis Y y) := by
  simp only [synthesis,star_sum,star_smul,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,tr_sum,tr_smul,h.pair,inv_inv,PiLp.inner_apply,
    convolution_apply,RCLike.inner_apply',Complex.star_def]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring

theorem adj : IsSelfAdjoint (convolution k) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪convolution k x,y⟫_ℂ = ⟪x,convolution k y⟫_ℂ
  rw [← inner_conj_symm,h.inner_conv,h.inner_conv,← Complex.star_def,← tr_star,
    star_mul,star_star]

theorem lower : Lower (convolution k) 0 := by
  intro x
  rw [zero_mul,form,ContinuousLinearMap.reApplyInnerSelf_apply,← inner_conj_symm,
    h.inner_conv,RCLike.conj_re]
  exact hs2_nonneg _

end GramLaw

end
end FixedCayley
