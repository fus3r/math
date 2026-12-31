import Positioning.Expansion.Mass

/-! Spectral transport by a normalizing element. For an arbitrary
frequency event, a factor two and an additive displacement cost
suffice, independently of the size of the event. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

def weight {X : Type} [Fintype X] (w : X → ℝ) (P : X → Prop) :=
  ∑ i, if P i then w i else 0

namespace Abelian
variable (U : Abelian W G) (π : Unitary G E)

theorem intertwine (g : G) (A : W ≃ₗ[ZMod p] W)
    (h : ∀ v, g * U.map v = U.map (A v) * g) (ℓ : Dual (ZMod p) W) (x : E) :
    π g (U.band π (A.dualMap ℓ) x) = U.band π ℓ (π g x) := by
  rw [band,band,_root_.map_smul,map_sum]
  apply congrArg (_ • ·)
  refine Fintype.sum_equiv A.toEquiv _ _ fun v => ?_
  rw [_root_.map_smul,LinearEquiv.dualMap_apply,← action,h,action]
  rfl

theorem growth (P : Dual (ZMod p) W → Prop) (x y : E) :
    weight (U.mass π y) P ≤ 2 * weight (U.mass π x) P + 2 * ‖y-x‖^2 := by
  rw [weight,weight,← U.parseval (p := p) π,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ℓ _
  rw [mass,mass,mass,U.band_sub]
  split
  · have hh := norm_le_norm_sub_add (U.band π ℓ y) (U.band π ℓ x)
    nlinarith [sq_nonneg (‖U.band π ℓ y - U.band π ℓ x‖ - ‖U.band π ℓ x‖),
      pow_le_pow_left₀ (norm_nonneg _) hh 2]
  positivity

theorem inverse (g : G) (x : E) : ‖π g⁻¹ x - x‖ = ‖π g x - x‖ := by
  rw [← (π g).norm_map (π g⁻¹ x - x),map_sub,← action,mul_inv_cancel,map_one]
  exact norm_sub_rev _ _

theorem transport (P : Dual (ZMod p) W → Prop) (g : G) (A : W ≃ₗ[ZMod p] W)
    (h : ∀ v, g * U.map v = U.map (A v) * g) (x : E) :
    weight (U.mass π x) (fun ℓ => P (A.dualMap ℓ)) ≤
      2 * weight (U.mass π x) P + 2 * ‖π g x - x‖^2 := by
  rw [← inverse π g x]
  refine le_trans (le_of_eq ?_) (U.growth π P x (π g⁻¹ x))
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


