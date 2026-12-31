import Positioning.Multiplicity.Hellinger

/-!
Affinity at a core shift. A second application of Bessel controls it
by the adjoint multiplier on the shifted private orbit.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I J : Type*} [Fintype I] [Fintype J]

theorem vector_cs (x y : I → E) :
    (∑ i, ⟪x i,y i⟫)^2 ≤ (∑ i, ‖x i‖^2) * ∑ i, ‖y i‖^2 := by
  have he := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum
    (fun i _ => abs_real_inner_le_norm (x i) (y i)))
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) he _).trans (sum_mul_sq_le_sq_mul_sq _ _ _)

theorem rotation_sq (b : OrthonormalBasis I ℝ E) (x v : J → E)
    (hx : ∀ i j, i ≠ j → ⟪x i,x j⟫ = 0) (hn : ∀ j, ⟪x j,x j⟫ = 1) :
    ∑ i, ‖∑ j, ⟪b i,x j⟫ • v j‖^2 = ∑ j, ‖v j‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have he (k : J) : (∑ i, ⟪b i,x j⟫ * ⟪b i,x k⟫) = ⟪x j,x k⟫ := by
    simp_rw [real_inner_comm (x j)]
    exact b.sum_inner_mul_inner _ _
  simp only [← sum_mul,he]
  rw [sum_eq_single j]
  · rw [hn,one_mul]
  · intro l _ hl; rw [hx _ _ hl.symm,zero_mul]
  · simp

theorem avg_map {H : Type*} [Fintype H] (Z : E →ₗ[ℝ] E) (u : H → E) :
    Z (avg u) = avg (fun h => Z (u h)) := by simp [avg]

namespace Coordinates
variable {I H : Type*} [Fintype I] [Fintype H] {z : H → E} (D : Coordinates I z)

variable (U : E ≃ₗᵢ[ℝ] E) (Z Z' : E →ₗ[ℝ] E)

theorem shifted_mean :
    (𝔼 h, ‖Z' (U (z h))‖^2) = ∑ i, D.a i^2 * ‖Z' (U (D.e i))‖^2 := by
  have h (u : H) : Z' (U (z u)) = ∑ i, ⟪D.e i,z u⟫ • Z' (U (D.e i)) := by
    conv_lhs => rw [← D.e.sum_repr (z u)]
    simp only [OrthonormalBasis.repr_apply_apply,map_sum,map_smul]
  simp only [h,orthogonal_sum _ D.off,D.diag]

theorem aff_pair (u : I → E) (hu : ∀ i, Z (u i) = D.a i • D.e i)
    (ht : ∀ x y, ⟪Z x,y⟫ = ⟪x,Z' y⟫) :
    D.affinity U =
      ∑ i, ⟪u i, ∑ j, ⟪D.e i,U (D.e j)⟫ • D.a j • Z' (U (D.e j))⟫ := by
  simp only [affinity,inner_sum,real_inner_smul_right,← ht,hu,real_inner_smul_left]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem shifted (ht : ∀ x y, ⟪Z x,y⟫ = ⟪x,Z' y⟫)
    {x : H → E} (hx : (𝔼 h, ‖x h‖^2) ≤ 1) (hz : ∀ h, Z (x h) = z h) :
    (D.affinity U)^2 ≤ 𝔼 h, ‖Z' (U (z h))‖^2 := by
  classical
  let u := fun i => avg fun h => D.d i h • x h
  have hu (i : I) : Z (u i) = D.a i • D.e i := by
    simp only [u,avg_map,map_smul,hz,D.coefficient]
  rw [D.aff_pair U Z Z' u hu ht]
  refine (vector_cs _ _).trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => sq_nonneg _) ((D.bessel x).trans hx)).trans ?_)
  rw [rotation_sq D.e (fun j => U (D.e j)) (fun j => D.a j • Z' (U (D.e j)))
    (by intro i j hij; simp [hij]) (by intro j; simp),D.shifted_mean]
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,le_refl]

end Coordinates

end
end Multiplicity

