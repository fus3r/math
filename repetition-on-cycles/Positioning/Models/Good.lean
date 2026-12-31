import Positioning.Models.Residual

/-! Approximation of a near eigenvector by a finite sum of good types. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)
variable {D : T.Place} {b c : T.Tag} {x y : T.Point}
variable {a δ t R α : ℝ}

theorem sum_alternative [Fintype L] [Nonempty L] {s : Finset T.Tag} {v : T.Tag → T.Point}
    (hs : ∀ b ∈ s, T.Stable (data b)) (hv : Typed v)
    (hα : 0 ≤ α) (hR : 0 < R)
    (h : ∀ D : T.Place, T.Valid D → T.Stable D →
      ∀ u ∈ T.exactAt D, ‖u‖ = 1 → ‖W.block D u - a • u‖ ≤ R → ⟪W.check D u,u⟫ ≤ α) :
    ⟪W.slots (∑ b ∈ s, v b),∑ b ∈ s, v b⟫ ≤
      α * ‖∑ b ∈ s, v b‖^2 + (R^2)⁻¹ * ‖W.walk (∑ b ∈ s, v b) - a • ∑ b ∈ s, v b‖^2 := by
  rw [W.slots_inner hs hv hv,hv.pythagoras]
  refine (sum_le_sum (s := s) fun b hb =>
    W.scalar_alternative hα hR (h (data b) (valid b) (hs b hb)) (hv b)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (W.block_residual hs hv a) (by positivity))

variable [Nonempty A] [Nonempty F] [Nonempty J]

theorem good_sum (hd : 0 < δ) (ht : 0 < t) (ht' : t ≤ 1) (he : error J ε ≤ t)
    (ha : δ ≤ |a|) (ha' : |a| ≤ 1) (hx : ‖x‖ = 1) (hr : ‖W.walk x - a • x‖ ≤ t) :
    ∃ (s : Finset T.Tag) (v : T.Tag → T.Point), (∀ b ∈ s, T.Stable (data b)) ∧ Typed v ∧
      ‖∑ b ∈ s, v b‖ ≤ 2 ∧ ‖x - ∑ b ∈ s, v b‖ ≤ t + Real.sqrt (10*t/δ) := by
  obtain ⟨s,v,hv,hy⟩ := approximate x ht
  let P (b : T.Tag) := T.Stable (data b)
  let y := ∑ b ∈ s, v b
  let z := ∑ b ∈ s with P b, v b
  let u := ∑ b ∈ s with ¬P b, v b
  have heq : z+u = y := sum_filter_add_sum_filter_not s P v
  have ho : ⟪z,u⟫ = 0 := hv.orthogonal (disjoint_filter_filter_not s s P) hv
  have hns : ‖z‖^2 + ‖u‖^2 = ‖y‖^2 := by
    rw [← heq,norm_add_sq_real,ho]; ring
  have hxy : ⟪y,u⟫ = ‖u‖^2 := by rw [← heq,inner_add_left,ho,zero_add,real_inner_self_eq_norm_sq]
  have hny : ‖y‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add y x
    rw [norm_sub_rev,hx] at hh
    change ‖x-y‖ < t at hy
    linarith
  have hsy : ‖y‖^2 ≤ 4 := by nlinarith [norm_nonneg y]
  have hnz : ‖z‖ ≤ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hnu : ‖u‖ ≤ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hi : |⟪W.walk y,u⟫| ≤ t*4 :=
    (W.bad s hv).trans (mul_le_mul he hsy (sq_nonneg _) ht.le)
  have hh : ‖W.walk y - a • y‖ ≤ 3*t :=
    (W.residual ha' x y).trans (by change ‖x-y‖ < t at hy; linarith)
  have hu := bad_size hd ht.le ha hxy hnu hi hh
  refine ⟨s.filter P,v,fun b hb => (mem_filter.mp hb).2,hv,hnz,?_⟩
  change ‖x-z‖ ≤ _
  rw [show x-z = x-y+u by rw [← heq]; abel]
  exact (norm_add_le _ _).trans (add_le_add hy.le hu)

end Sample

end
end Multiplicity.Models

