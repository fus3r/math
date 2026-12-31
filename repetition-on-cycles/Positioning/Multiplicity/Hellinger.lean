import Positioning.Multiplicity.Bessel

/-!
Hellinger comparison for a permuted list of vectors. This finite
inequality needs neither a block decomposition of a star algebra nor
a choice of polar decompositions.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

theorem weighted_cs {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f g : I → ℝ) :
    (∑ i, w i * f i * g i)^2 ≤ (∑ i, w i * f i ^ 2) * ∑ i, w i * g i ^ 2 := by
  have he := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i) * f i)
    (fun i => Real.sqrt (w i) * g i)
  have hh (i : I) : Real.sqrt (w i) * f i * (Real.sqrt (w i) * g i) = w i * f i * g i := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hw i),mul_assoc]
  simpa only [hh,mul_pow,Real.sq_sqrt (hw _)] using he

namespace Coordinates
variable {I H : Type*} [Fintype I] [Fintype H] {z : H → E} (D : Coordinates I z)

def affinity (U : E ≃ₗᵢ[ℝ] E) :=
  ∑ i, ∑ j, D.a i * D.a j * ⟪D.e i,U (D.e j)⟫^2

theorem aff_pos (U : E ≃ₗᵢ[ℝ] E) : 0 ≤ D.affinity U :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (D.pos i) (D.pos j)) (sq_nonneg _)

@[simp] theorem aff_id : D.affinity 1 = ∑ i, D.a i ^ 2 := by
  classical
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · change D.a i * D.a i * ⟪D.e i,D.e i⟫^2 = _
    simp [sq]
  · intro j _ hj
    change D.a i * D.a j * ⟪D.e i,D.e j⟫^2 = _
    simp [Ne.symm hj]
  · simp

variable [Nonempty H]

theorem overlap_pair (U : E ≃ₗᵢ[ℝ] E) (e : Equiv.Perm H) :
    (𝔼 h, ⟪z h,U (z (e h))⟫) =
      ∑ i, ∑ j, D.a i * D.a j * ⟪D.e i,U (D.e j)⟫ * D.overlap e i j := by
  have he (h : H) :
      ⟪z h,U (z (e h))⟫ =
        ∑ i, ∑ j, (D.a i * D.a j * ⟪D.e i,U (D.e j)⟫) * (D.d i h * D.d j (e h)) := by
    conv_lhs =>
      lhs; rw [← D.reconstruct h]
    conv_lhs =>
      rhs; arg 2; rw [← D.reconstruct (e h)]
    simp only [map_sum,map_smul,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [he,expect_sum_comm,← mul_expect,overlap]

theorem hellinger (U : E ≃ₗᵢ[ℝ] E) (e : Equiv.Perm H) :
    (𝔼 h, ⟪z h,U (z (e h))⟫)^2 ≤ D.affinity U * 𝔼 h, ‖z h‖^2 := by
  have he := weighted_cs (fun p : I × I => D.a p.1 * D.a p.2)
    (fun _ => mul_nonneg (D.pos _) (D.pos _)) (fun p => ⟪D.e p.1,U (D.e p.2)⟫)
    (fun p => D.overlap e p.1 p.2)
  simp only [Fintype.sum_prod_type] at he
  rw [D.overlap_pair,← D.norm_sq]
  exact he.trans (mul_le_mul_of_nonneg_left (D.overlap_bound e) (D.aff_pos U))

end Coordinates

end
end Multiplicity

