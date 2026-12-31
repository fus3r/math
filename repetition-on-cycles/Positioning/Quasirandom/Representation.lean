import Positioning.Quasirandom.Mask

/-! Transfer from scalar functions to any finite orthogonal
representation, retaining the zero-frequency correction exactly. -/
namespace Multiplicity.Quasirandom
open Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable (ρ : Rep G E) (x : E)

def residual (b : G) : ℝ := ⟪x,ρ b x⟫ - 𝔼 g, ⟪x,ρ g x⟫

def coord {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ E) (j : J) (g : G) :=
  ⟪e j,ρ g x⟫

variable {J : Type} [Fintype J] (e : OrthonormalBasis J ℝ E)

theorem coord_square : ∑ j, square (coord ρ x e j) = ‖x‖^2 := by
  unfold square coord
  rw [← expect_sum_comm]
  have he (g) : (∑ j, ⟪e j,ρ g x⟫ ^ 2) = ‖x‖^2 := by
    simpa only [Real.norm_eq_abs,sq_abs,(ρ g).norm_map] using e.sum_sq_norm_inner_right (ρ g x)
  simp only [he,Fintype.expect_const]

theorem coord_sum (b : G) : ∑ j, coefficient (coord ρ x e j) (coord ρ x e j) b =
    ⟪x,ρ b x⟫ := by
  unfold coefficient coord
  rw [← expect_sum_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := G) ⟪x,ρ b x⟫)
  refine expect_congr rfl fun g _ => ?_
  rw [← (ρ g).inner_map_map x (ρ b x),← action,← e.sum_inner_mul_inner]
  exact sum_congr rfl fun j _ => by rw [real_inner_comm (ρ g x),mul_comm]

theorem coord_unif (f : G → ℝ) : (𝔼 b, coefficient f f b) = (𝔼 g, f g)^2 := by
  unfold coefficient
  have he (g : G) : (𝔼 b, f (g*b)) = 𝔼 b, f b := Cayley.mean_perm (Equiv.mulLeft g) f
  rw [expect_comm]
  simp only [← expect_mul,he,← mul_expect,sq]

theorem coord_residual (b : G) :
    residual ρ x b = ∑ j, (coefficient (coord ρ x e j) (coord ρ x e j) b -
      (𝔼 g, coord ρ x e j g)^2) := by
  simp_rw [← coord_unif]
  rw [sum_sub_distrib,← expect_sum_comm]
  simp only [coord_sum,residual]

theorem representation [FiniteDimensional ℝ E] {s : I → G} {ε r : ℝ}
    (hr : Small G r) (hm : Mixing s ε) (he : 0 ≤ ε)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) :
    |𝔼 i, w i * residual ρ x (s i)| ≤ Real.sqrt (ε+r) * ‖x‖^2 := by
  let e := stdOrthonormalBasis ℝ E
  simp_rw [coord_residual ρ x e,mul_sum]
  rw [expect_sum_comm,← coord_square ρ x e,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  exact centered_mask hr hm he w hw _

end
end Multiplicity.Quasirandom

