import Positioning.Deletion.Semidirect

/-! Add comparison and projection errors before restricting to any
subgroup or changing the normalization after deletion. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open MultiplicityAudit SemidirectProduct Cayley
variable {N K I : Type} [Group N] [Group K] [Fintype K] [Fintype N] [Fintype I]
  {α : K →* MulAut N} [Fintype (N ⋊[α] K)]

open Transfer
variable (s : I → N ⋊[α] K) (H : I → Subgroup N) [∀ i, Fintype (H i)]
    (ha : ∀ i, (s i).left ∈ H i) (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i)

include ha hs

theorem form_identity (w : I → ℝ) (f : N ⋊[α] K → ℝ) :
    (Fintype.card (N ⋊[α] K) : ℝ) *
      (weighted (fun i x => x * s i) w f -
        𝔼 i, w i * Weighted.term s H (AllBlocks.scalar f) i) =
      𝔼 i, w i * value (leftRep α) (H i) (coreRep α) (vec f) (s i).right := by
  rw [weighted,← expect_sub_distrib,mul_expect]
  apply expect_congr rfl
  intro i _
  rw [term_eq s H ha hs,form_value,← mul_sub]
  simp only [Function.comp_def,sub_sub_cancel,mul_left_comm]

theorem ambient {d δ : ℝ} (h : Weighted.Every s H δ)
    (hp : ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
      ∀ x, -d * ‖x‖^2 ≤ 𝔼 i, w i * value (leftRep α) (H i) (coreRep α) x (s i).right) :
    UniformLower (fun i x => x * s i) (δ+d) := by
  intro w hw hw' f
  have hh := hp w hw hw' (vec f)
  rw [← form_identity s H ha hs,norm_sq,mul_left_comm] at hh
  have he := le_of_mul_le_mul_left hh
    (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card (N ⋊[α] K))
  have hu := (abs_le.mp (regular s H h w hw hw' f)).1
  linarith

end
end Multiplicity.Deletion

