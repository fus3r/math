import Positioning.Multiplicity.Rotation

/-!
Scalar core expansion applied to the affinity kernel. The functions
under the scalar walk are explicit matrix coefficients of the rotated
square root of the covariance matrix.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

def correlation {K T : Type*} [Group K] [Fintype K] [Fintype T]
    (s : T → K) (f : K → ℝ) :=
  𝔼 g, 𝔼 t, f g * f (g * s t)

def Expands {K T : Type*} [Group K] [Fintype K] [Fintype T]
    (s : T → K) (e : ℝ) : Prop :=
  ∀ f : K → ℝ, correlation s f ≤ correlation id f + e * (𝔼 g, f g ^ 2)

theorem tensor_pair {I : Type*} [Fintype I] (b : OrthonormalBasis I ℝ E) (x y : E) :
    (∑ p : I × I, (⟪b p.1,x⟫ * ⟪b p.2,x⟫) * (⟪b p.1,y⟫ * ⟪b p.2,y⟫)) = ⟪x,y⟫^2 := by
  rw [Fintype.sum_prod_type,← b.sum_inner_mul_inner x y,sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by simp_rw [real_inner_comm x]; ring

namespace Coordinates
variable {I H : Type*} [Fintype I] [Fintype H] {z : H → E} (D : Coordinates I z)

def entries (U : E ≃ₗᵢ[ℝ] E) (p : I × I) :=
  ∑ i, D.a i * (⟪D.e p.1,U (D.e i)⟫ * ⟪D.e p.2,U (D.e i)⟫)

theorem entry_pair (V U : E ≃ₗᵢ[ℝ] E) :
    ∑ p, D.entries V p * D.entries (V * U) p = D.affinity U := by
  unfold entries affinity
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_mul_mul_comm (D.a i) _ (D.a j) _, ← mul_sum,tensor_pair]
  rw [show (V * U) (D.e j) = V (U (D.e j)) from rfl,LinearIsometryEquiv.inner_map_map]

theorem entry_sq (V : E ≃ₗᵢ[ℝ] E) :
    (∑ p, (D.entries V p)^2) = ∑ i, D.a i ^ 2 := by
  simpa only [sq,mul_one,D.aff_id] using D.entry_pair V 1

variable {K T : Type*} [Group K] [Fintype K] [Fintype T]
    [Nonempty T] (ρ : Rep K E)

omit [Nonempty T] in
theorem correlate (s : T → K) :
    ∑ p, correlation s (fun g => D.entries (ρ g) p) = 𝔼 t, D.affinity (ρ (s t)) := by
  simp only [correlation,← expect_sum_comm,map_mul,D.entry_pair]
  rw [Fintype.expect_const]

omit [Nonempty T] in
theorem expand {s : T → K} {e : ℝ} (h : Expands s e) :
    (𝔼 t, D.affinity (ρ (s t))) ≤ (𝔼 g, D.affinity (ρ g)) + e * ∑ i, (D.a i)^2 := by
  have he := sum_le_sum (s := univ) (fun p _ => h (fun g => D.entries (ρ g) p))
  rw [D.correlate, sum_add_distrib,D.correlate, ← mul_sum, ← expect_sum_comm] at he
  simpa only [D.entry_sq,Fintype.expect_const,id_eq] using he

end Coordinates

end
end Multiplicity

