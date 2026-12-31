import Positioning.Weighted.Uniform

/-! Specialize the weighted comparison to real functions on the
ambient group. Keep the individual terms before the weight average. -/
namespace Multiplicity.Deletion
open Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open MultiplicityAudit SemidirectProduct Cayley
variable {N K I : Type} [Group N] [Group K] [Fintype K] [Fintype N] [Fintype I]
  {α : K →* MulAut N} [Fintype (N ⋊[α] K)]

open AllBlocks
variable (s : I → N ⋊[α] K) (H : I → Subgroup N) [∀ i, Fintype (H i)]

omit [Fintype I] in
theorem term_eq (ha : ∀ i, (s i).left ∈ H i)
    (hs : ∀ i g x, α g x ∈ H i ↔ x ∈ H i) (f : N ⋊[α] K → ℝ) (i : I) :
    Weighted.term s H (AllBlocks.scalar f) i =
      pair f (fun x => f (x * s i)) -
      𝔼 d : H i, pair f (fun x => f (x * (inc α (H i) d * inr (s i).right))) := by
  have he : (𝔼 d : H i, pair f (fun x => f (x * (inc α (H i) d * inr (s i).right)))) =
      𝔼 d : H i, pair f (fun x => f (x * inc α (H i) d * s i)) := by
    symm
    refine Fintype.expect_equiv (Equiv.mulRight (⟨(s i).left,ha i⟩ : H i)) _ _ fun d => ?_
    simp only [mul_assoc,private_step (ha i),Equiv.coe_mulRight,pureShift]
  rw [he,pair]
  simp only [pair]
  rw [expect_comm (s := (univ : Finset (H i))),← expect_sub_distrib,prod_avg]
  refine expect_congr rfl fun g _ => ?_
  unfold AllBlocks.scalar
  rw [expect_comm (s := (univ : Finset (H i)))]
  simp only [← mul_expect,resample_at s H ha hs,expect_sub_distrib]
  rfl

theorem regular {δ : ℝ} (h : Weighted.Every s H δ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (f : N ⋊[α] K → ℝ) :
    |𝔼 i, w i * Weighted.term s H (AllBlocks.scalar f) i| ≤ δ * pair f f := by
  have hh := h _ (translation N) translation_unitary (bundle f) w hw hw'
  rw [← kernel_energy (translation N) (bundle f),bundle_kernel] at hh
  simp only [Weighted.term,energy,← mul_expect,← mul_sub] at hh
  rw [← scalar_energy f]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card N)
  rw [← abs_of_pos (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card N),← abs_mul]
  simp only [abs_of_pos (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card N),
    mul_expect,Weighted.term,mul_sub,energy,mul_left_comm (Fintype.card N : ℝ)] at hh ⊢
  exact hh

end
end Multiplicity.Deletion

