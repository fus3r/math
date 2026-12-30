import Positioning.FixedCayley.Probability
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A nontrivial linear transformation of finite period has a
nontrivial eigenvalue. The restriction below avoids diagonalization. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : End ℂ V} {n : ℕ}

theorem finite_period (hn : 0 < n) (hp : T^n = 1) (ht : T ≠ 1) :
    ∃ (a : ℂ) (v : V), T.HasEigenvector a v ∧ a ≠ 1 ∧ a^n = 1 := by
  let S := ∑ i ∈ range n, T^i
  let W := LinearMap.ker S
  have he : S * (T-1) = 0 := (geom_sum_mul T n).trans (sub_eq_zero.mpr hp)
  have hc : S*T = S := by
    rw [mul_sub,mul_one] at he
    exact sub_eq_zero.mp he
  have hi : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    change S (T x) = 0
    rw [← End.mul_apply,hc]
    exact hx
  have hnz : Nontrivial W := by
    apply Submodule.nontrivial_iff_ne_bot.mpr
    intro hw
    apply ht
    ext x
    have hm : (T-1) x ∈ W := by
      change S ((T-1) x) = 0
      rw [← End.mul_apply,he,LinearMap.zero_apply]
    rw [hw] at hm
    exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hm)
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (T.restrict hi)
  obtain ⟨v,hv⟩ := ha.exists_hasEigenvector
  have hx : T.HasEigenvector a v.val :=
    ⟨End.mem_eigenspace_iff.mpr (congrArg Subtype.val hv.apply_eq_smul),
      fun h => hv.2 (Subtype.ext h)⟩
  refine ⟨a,v.val,hx,?_,?_⟩
  · intro h
    have hh : S v.val = 0 := v.property
    simp only [S,LinearMap.sum_apply,hx.pow_apply,h,one_pow,one_smul,sum_const,card_range] at hh
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hh
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hx.2) hh
  · apply smul_left_injective ℂ hx.2
    exact (hx.pow_apply n).symm.trans (by simp [hp])

end
end FixedCayley
