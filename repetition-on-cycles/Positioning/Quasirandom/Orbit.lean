import Positioning.Quasirandom.Dimension
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The second moment of matrix coefficients as the quadratic
form of a positive equivariant operator. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E G : Type} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (π : Unitary G E) (y : E)

def gram : E →ₗ[ℂ] E where
  toFun x := ∑ b : G, ⟪π b y,x⟫_ℂ • π b y
  map_add' x z := by simp only [inner_add_right,add_smul,sum_add_distrib]
  map_smul' c x := by simp only [inner_smul_right,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem gram_apply (x : E) : gram π y x = ∑ b, ⟪π b y,x⟫_ℂ • π b y := rfl

theorem gram_symm : (gram π y).IsSymmetric := by
  intro x z
  rw [gram_apply,gram_apply,sum_inner,inner_sum]
  exact sum_congr rfl fun b _ => by
    rw [inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem gram_action (g : G) (x : E) : gram π y (π g x) = π g (gram π y x) := by
  rw [gram_apply,gram_apply,map_sum]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro b
  rw [Equiv.coe_mulLeft,Expansion.action,(π g).inner_map_map,map_smul]

theorem inner_product (x z : E) :
    ⟪z,x⟫_ℂ * ⟪x,z⟫_ℂ = (↑(‖⟪z,x⟫_ℂ‖^2) : ℂ) := by
  rw [← inner_conj_symm x z,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem gram_sum (x : E) :
    ⟪x,gram π y x⟫_ℂ = ((∑ b, ‖⟪π b y,x⟫_ℂ‖^2 : ℝ) : ℂ) := by
  rw [gram_apply,inner_sum,Complex.ofReal_sum]
  exact sum_congr rfl fun b _ => by rw [inner_smul_right,inner_product]

theorem gram_unit {a : ℝ} {z : E} (hz : ‖z‖ = 1) (he : gram π y z = (a:ℂ) • z) :
    (∑ b, ‖⟪π b y,z⟫_ℂ‖^2) = a := by
  apply Complex.ofReal_injective
  rw [← gram_sum,he,inner_smul_right,inner_self_eq_norm_sq_to_K,hz]
  simp

end
end Multiplicity.Quasirandom

