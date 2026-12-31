import Positioning.Multiplicity.Hilbert
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
Covariance coordinates for the finite-dimensional part of multiplicity.tex
§6. The vectors may be indexed by any finite probability space with the
uniform law. Real isometries suffice.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I H : Type*} [Fintype I] [Fintype H] [Nonempty H]

def covariance (z : H → E) : E →ₗ[ℝ] E where
  toFun x := avg fun h => ⟪x,z h⟫ • z h
  map_add' x y := by simp only [inner_add_left,add_smul,avg_add]
  map_smul' t x := by simp only [real_inner_smul_left,mul_smul,avg_smul,RingHom.id_apply]

omit [Nonempty H] in
theorem covariance_pair (z : H → E) (x y : E) :
    ⟪covariance z x,y⟫ = 𝔼 h, ⟪x,z h⟫ * ⟪y,z h⟫ := by
  change ⟪avg _,_⟫ = _
  rw [avg_inner]
  exact expect_congr rfl fun h _ => by rw [real_inner_smul_left, real_inner_comm y (z h)]

omit [Nonempty H] in
theorem covariance_sym (z : H → E) : (covariance z).IsSymmetric := by
  intro u v
  rw [real_inner_comm (covariance z v) u,covariance_pair,covariance_pair]
  exact expect_congr rfl fun _ _ => mul_comm _ _

structure Coordinates (I : Type*) [Fintype I] (z : H → E) where
  e : OrthonormalBasis I ℝ E
  a : I → ℝ
  pos : ∀ i, 0 ≤ a i
  diag : ∀ i, (𝔼 h, ⟪e i, z h⟫^2) = a i ^ 2
  off : ∀ i j, i ≠ j → (𝔼 h, ⟪e i,z h⟫ * ⟪e j,z h⟫) = 0

def coordinates [FiniteDimensional ℝ E] (z : H → E) :
    Coordinates (Fin (Module.finrank ℝ E)) z where
  e := (covariance_sym z).eigenvectorBasis rfl
  a i := Real.sqrt (𝔼 h, ⟪(covariance_sym z).eigenvectorBasis rfl i, z h⟫^2)
  pos i := Real.sqrt_nonneg _
  diag i := (Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)).symm
  off i j h := by
    rw [← covariance_pair, (covariance_sym z).apply_eigenvectorBasis,
      real_inner_smul_left, OrthonormalBasis.inner_eq_ite,ite_eq_right h,mul_zero]

namespace Coordinates
variable {z : H → E} (D : Coordinates I z)

def d (i : I) (h : H) := (D.a i)⁻¹ * ⟪D.e i,z h⟫

omit [Nonempty H] in
theorem norm_sq : (∑ i, D.a i ^ 2) = 𝔼 h, ‖z h‖^2 := by
  simp only [← D.diag,← expect_sum_comm,D.e.sum_sq_inner_right]

omit [Nonempty H] in
theorem d_off {i j : I} (h : i ≠ j) : (𝔼 u, D.d i u * D.d j u) = 0 := by
  simp only [d,mul_mul_mul_comm (D.a i)⁻¹ _ (D.a j)⁻¹,← mul_expect,D.off i j h,mul_zero]

omit [Nonempty H] in
theorem d_diagonal (i : I) : (𝔼 h, D.d i h ^ 2) ≤ 1 := by
  simp only [d,mul_pow,← mul_expect,D.diag,inv_pow]
  by_cases h : D.a i = 0
  · simp [h]
  · rw [inv_mul_cancel₀ (by positivity)]

theorem coord (i : I) (h : H) : D.a i * D.d i h = ⟪D.e i,z h⟫ := by
  by_cases ha : D.a i = 0
  · have hs : ∑ u, ⟪D.e i,z u⟫^2 = 0 := by
      have hh := D.diag i
      rw [Fintype.expect_eq_sum_div_card,ha,zero_pow (by decide : (2:ℕ) ≠ 0),
        div_eq_zero_iff] at hh
      exact hh.resolve_right (by positivity)
    have ht := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs h (mem_univ _)
    rw [ha,zero_mul, sq_eq_zero_iff.mp ht]
  · rw [d,mul_inv_cancel_left₀ ha]

theorem reconstruct (h : H) : (∑ i, (D.a i * D.d i h) • D.e i) = z h := by
  simpa only [D.coord,OrthonormalBasis.repr_apply_apply] using D.e.sum_repr (z h)

omit [Nonempty H] in
theorem coefficient (i : I) : avg (fun h => D.d i h • z h) = D.a i • D.e i := by
  apply ext_inner_right ℝ
  intro y
  rw [← D.e.sum_inner_mul_inner _ y,← D.e.sum_inner_mul_inner (D.a i • D.e i) y]
  refine sum_congr rfl fun j _ => ?_
  rw [avg_inner,real_inner_smul_left]
  simp_rw [real_inner_smul_left,real_inner_comm (D.e j)]
  classical
  by_cases hij : i = j
  · subst j
    rw [OrthonormalBasis.inner_eq_ite,ite_eq_left rfl,mul_one]
    apply congrArg (· * ⟪D.e i,y⟫)
    simp only [d,mul_assoc,← sq,← mul_expect,D.diag]
    by_cases h : D.a i = 0
    · simp [h]
    rw [sq,inv_mul_cancel_left₀ h]
  · rw [OrthonormalBasis.inner_eq_ite,ite_eq_right (Ne.symm hij)]
    simp only [d,mul_assoc,← mul_expect,D.off i j hij, mul_zero,zero_mul]

end Coordinates

end
end Multiplicity

