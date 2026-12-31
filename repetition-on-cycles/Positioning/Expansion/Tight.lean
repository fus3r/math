import Positioning.Expansion.Transport

/-! Spectral transport with coefficient strictly below two, so that
the four possible targets already give a strict gain. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

namespace Abelian
variable (U : Abelian W G) (π : Unitary G E)

theorem growth_tight (P : Dual (ZMod p) W → Prop) (x y : E) :
    weight (U.mass π y) P ≤ (3/2) * weight (U.mass π x) P + 3 * ‖y-x‖^2 := by
  rw [weight,weight,← U.parseval (p := p) π,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ℓ _
  rw [mass,mass,mass,U.band_sub]
  split
  · have hh := norm_le_norm_sub_add (U.band π ℓ y) (U.band π ℓ x)
    nlinarith [sq_nonneg (2*‖U.band π ℓ y - U.band π ℓ x‖ - ‖U.band π ℓ x‖),
      pow_le_pow_left₀ (norm_nonneg _) hh 2]
  positivity

theorem transport_tight (P : Dual (ZMod p) W → Prop) (g : G) (A : W ≃ₗ[ZMod p] W)
    (h : ∀ v, g * U.map v = U.map (A v) * g) (x : E) :
    weight (U.mass π x) (fun ℓ => P (A.dualMap ℓ)) ≤
      (3/2) * weight (U.mass π x) P + 3 * ‖π g x - x‖^2 := by
  rw [← inverse π g x]
  refine le_trans (le_of_eq ?_) (U.growth_tight π P x (π g⁻¹ x))
  apply Fintype.sum_equiv A.dualMap.toEquiv
  intro ℓ
  have he : π g (π g⁻¹ x) = x := by rw [← action,mul_inv_cancel,map_one]; rfl
  change _ = if P (A.dualMap ℓ) then U.mass π (π g⁻¹ x) (A.dualMap ℓ) else 0
  have hi := U.intertwine π g A h ℓ (π g⁻¹ x)
  rw [he] at hi
  simp only [mass,← hi,LinearIsometryEquiv.norm_map]

end Abelian

end
end Multiplicity.Expansion



