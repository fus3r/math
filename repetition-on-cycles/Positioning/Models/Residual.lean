import Positioning.Models.Estimates

/-! The sum of squared residuals in good blocks is bounded by the
squared residual of their sum, allowing for leakage into bad blocks. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)
variable {D : T.Place} {b c : T.Tag} {x y : T.Point}

theorem block_residual {s : Finset T.Tag} {v : T.Tag → T.Point}
    (hs : ∀ b ∈ s, T.Stable (data b)) (hv : Typed v) (a : ℝ) :
    ∑ b ∈ s, ‖W.block (data b) (v b) - a • v b‖^2 ≤
      ‖W.walk (∑ b ∈ s, v b) - a • ∑ b ∈ s, v b‖^2 := by
  let w (b : T.Tag) := if T.Stable (data b) then W.block (data b) (v b) - a • v b else 0
  have hw : Typed w := by
    intro b
    unfold w
    split
    · exact (piece b).sub_mem (W.block_exact ‹_› (hv b)) ((piece b).smul_mem _ (hv b))
    · exact Submodule.zero_mem _
  let Y := W.walk (∑ b ∈ s, v b) - a • ∑ b ∈ s, v b
  let Z := ∑ b ∈ s, w b
  have he : ‖Z‖^2 = ∑ b ∈ s, ‖W.block (data b) (v b) - a • v b‖^2 := by
    rw [hw.pythagoras]
    exact sum_congr rfl fun b hb => by rw [show w b = _ from ite_eq_left (hs b hb)]
  have hi : ⟪Y,Z⟫ = ‖Z‖^2 := by
    unfold Y Z
    rw [inner_sub_left,W.walk_inner hs hv hw,real_inner_smul_left,hv.diagonal hw,mul_sum,
      ← sum_sub_distrib,hw.pythagoras]
    refine sum_congr rfl fun b hb => ?_
    rw [← real_inner_smul_left,← inner_sub_left]
    have hz : w b = W.block (data b) (v b) - a • v b := ite_eq_left (hs b hb)
    rw [← hz,real_inner_self_eq_norm_sq]
  rw [← he]
  have h := sq_nonneg ‖Y-Z‖
  rw [norm_sub_sq_real,hi] at h
  change _ ≤ ‖Y‖^2
  linarith

theorem scalar_alternative [Fintype L] [Nonempty L] {x : T.Point} {a α R : ℝ}
    (hα : 0 ≤ α) (hR : 0 < R)
    (h : ∀ u ∈ T.exactAt D, ‖u‖ = 1 → ‖W.block D u - a • u‖ ≤ R → ⟪W.check D u,u⟫ ≤ α)
    (hx : x ∈ T.exactAt D) :
    ⟪W.check D x,x⟫ ≤ α * ‖x‖^2 + (R^2)⁻¹ * ‖W.block D x - a • x‖^2 := by
  by_cases hn : x = 0
  · rw [hn,inner_zero_right]
    positivity
  have hp := norm_pos_iff.mpr hn
  by_cases hr : ‖W.block D x - a • x‖ ≤ R * ‖x‖
  · let c := ‖x‖⁻¹
    have hc : 0 < c := by unfold c; positivity
    have h1 : ‖c • x‖ = 1 := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,inv_mul_cancel₀ hp.ne']
    have h2 : ‖W.block D (c • x) - a • (c • x)‖ ≤ R := by
      rw [block_smul,smul_comm a,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
      exact (inv_mul_le_iff₀ hp).mpr (by rwa [mul_comm])
    have he := h _ ((T.exactAt D).smul_mem _ hx) h1 h2
    rw [check_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq] at he
    unfold c at he
    rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_comm] at he
    exact he.trans (le_add_of_nonneg_right (by positivity))
  · have he := (le_abs_self _).trans ((abs_real_inner_le_norm (W.check D x) x).trans
      (mul_le_mul_of_nonneg_right (W.check_norm _ _) (norm_nonneg _)))
    rw [← sq] at he
    refine he.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [le_inv_mul_iff₀ (by positivity),← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (le_of_not_ge hr) _

end Sample

end
end Multiplicity.Models

