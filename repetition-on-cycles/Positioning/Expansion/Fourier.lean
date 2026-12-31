import Positioning.LocalMix.Frequency
import Positioning.Words.Construction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Spectral bands for an arbitrary finite elementary abelian
subgroup. Normalize by the number of characters. This avoids
choosing any basis of the underlying vector space. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Unitary (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  G →* (E ≃ₗᵢ[ℂ] E)

structure Abelian (W G : Type) [AddCommGroup W] [Group G] where
  map : W → G
  zero : map 0 = 1
  add : ∀ u v, map (u+v) = map u * map v

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

scoped instance chars : Fintype (Dual (ZMod p) W) := @Fintype.ofFinite _ Words.dual_finite

theorem char_sum (v : W) :
    (∑ ℓ : Dual (ZMod p) W, stdAddChar (-(ℓ v))) =
      if v = 0 then (Fintype.card (Dual (ZMod p) W) : ℂ) else 0 := by
  split
  · subst v; simp
  rename_i hv
  obtain ⟨d,hd⟩ := not_forall.mp (mt (forall_dual_apply_eq_zero_iff (ZMod p) v).mp hv)
  have he := Equiv.sum_comp (Equiv.addLeft d) (fun ℓ : Dual (ZMod p) W => stdAddChar (-(ℓ v)))
  simp only [Equiv.coe_addLeft,LinearMap.add_apply,neg_add,map_add_eq_mul,← mul_sum] at he
  by_contra hs
  have hn := mul_right_cancel₀ hs (he.trans (one_mul _).symm)
  rw [← map_zero_eq_one (stdAddChar (N := p))] at hn
  exact hd (neg_eq_zero.mp (injective_stdAddChar hn))

theorem action (π : Unitary G E) (g h : G) (x : E) : π (g*h) x = π g (π h x) := by
  rw [map_mul]; rfl

namespace Abelian
variable (U : Abelian W G) (π : Unitary G E)

def band (ℓ : Dual (ZMod p) W) (x : E) : E :=
  (Fintype.card (Dual (ZMod p) W) : ℂ)⁻¹ • ∑ v : W, stdAddChar (-(ℓ v)) • π (U.map v) x

theorem sum_band (x : E) : ∑ ℓ : Dual (ZMod p) W, U.band π ℓ x = x := by
  simp only [band,← Finset.smul_sum]
  rw [sum_comm]
  simp only [← Finset.sum_smul,char_sum,ite_smul,zero_smul,sum_ite_eq',mem_univ,
    ite_true,U.zero,map_one]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (Dual (ZMod p) W) : ℂ) ≠ 0) x

theorem mode (ℓ : Dual (ZMod p) W) (x : E) (v : W) :
    π (U.map v) (U.band π ℓ x) = stdAddChar (ℓ v) • U.band π ℓ x := by
  rw [band,_root_.map_smul,map_sum,smul_comm (stdAddChar _),Finset.smul_sum (r := stdAddChar (ℓ v))]
  apply congrArg (_ • ·)
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ fun a => ?_
  rw [Equiv.coe_addLeft,_root_.map_smul,← action,← U.add,smul_smul,← map_add_eq_mul,map_add ℓ]
  simp

theorem band_sub (ℓ : Dual (ZMod p) W) (x y : E) :
    U.band π ℓ (x-y) = U.band π ℓ x - U.band π ℓ y := by
  simp only [band,map_sub,smul_sub,sum_sub_distrib]

end Abelian

end
end Multiplicity.Expansion

