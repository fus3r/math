import Positioning.Models.Loss

/-! Quadratic bound for the part of a centered step landing at
a bad type. No spectral assumption on that type is made. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)

theorem centered_norm (j : Idx A F J) (x : T.Point) : ‖W.centered j x‖ ≤ ‖x‖ := by
  rw [centered,LinearIsometryEquiv.norm_map]
  apply mask_norm

theorem test_norm (l : L) (x : T.Point) : ‖W.test l x‖ ≤ ‖x‖ := by
  refine (W.mask_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  apply mask_norm

theorem centered_sum (j : Idx A F J) (s : Finset T.Tag) (v : T.Tag → T.Point) :
    W.centered j (∑ b ∈ s, v b) = ∑ b ∈ s, W.centered j (v b) := by
  simp only [centered,map_sum]

theorem test_sum (l : L) (s : Finset T.Tag) (v : T.Tag → T.Point) :
    W.test l (∑ b ∈ s, v b) = ∑ b ∈ s, W.test l (v b) := by
  simp only [test,map_sum]

variable [Nonempty A] [Nonempty F] [Nonempty J]

theorem bad (s : Finset T.Tag) {v : T.Tag → T.Point} (hv : Typed v) :
    |⟪W.walk (∑ b ∈ s, v b),∑ c ∈ s with ¬T.Stable (data c), v c⟫| ≤
      error J ε * ‖∑ b ∈ s, v b‖^2 := by
  let r (j : Idx A F J) (b c : T.Tag) :=
    if ¬T.Stable (data c) then ⟪W.centered j (v b),v c⟫ else 0
  have he (j : Idx A F J) (b c : T.Tag) : |r j b c| ≤ ‖v b‖ * ‖v c‖ := by
    unfold r
    split
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (W.centered_norm j _) (norm_nonneg _))
    simp only [abs_zero]
    positivity
  have hh (j : Idx A F J) (b : T.Tag) (_ : b ∈ s) (c : T.Tag) (_ : c ∈ s)
      (h : r j b c ≠ 0) : (∀ᶠ i in along, move _ (W.letter j i) (data b i) = data c i) ∧
        ¬T.Stable (data c) := by
    unfold r at h
    split at h
    · exact ⟨action_support (W.preserves j) (W.mask_keeps _ (hv b)) (hv c) h,‹_›⟩
    contradiction
  have hb := W.eventual_flow s (fun b => ‖v b‖) (fun _ => norm_nonneg _) r he hh
  have ht := ge_of_tendsto ((limit_loss T J ε s.card).mul_const (∑ b ∈ s, ‖v b‖^2)) hb
  rw [walk,avg_inner,hv.pythagoras]
  simp only [W.centered_sum,sum_inner]
  simp only [inner_sum]
  simp only [sum_filter]
  exact ht

end Sample

end
end Multiplicity.Models

