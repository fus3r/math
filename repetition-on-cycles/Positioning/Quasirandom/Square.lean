import Positioning.Quasirandom.Regular

/-! Squaring a matrix coefficient amounts to the right-regular
action on diagonal orbits of ordered pairs. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]


def twin (f : G → ℝ) (a g : G) := f g * f (a*g)

omit [Group G] in
theorem square_nonneg (f : G → ℝ) : 0 ≤ square f := expect_nonneg fun _ _ => sq_nonneg _

theorem twin_square (f : G → ℝ) : (𝔼 a, square (twin f a)) = (square f)^2 := by
  have he (g : G) : (𝔼 a, f (a*g)^2) = square f :=
    Cayley.mean_perm (Equiv.mulRight g) (fun u => f u^2)
  unfold square twin
  rw [expect_comm]
  simp only [mul_pow,← mul_expect,he,← expect_mul]
  exact (sq _).symm

theorem coefficient_sq (f h : G → ℝ) (b : G) :
    (coefficient f h b)^2 = 𝔼 a, coefficient (twin f a) (twin h a) b := by
  unfold coefficient
  rw [sq,expect_mul,expect_comm]
  apply expect_congr rfl
  intro g _
  rw [mul_expect]
  symm
  refine Fintype.expect_equiv (Equiv.mulRight g) _ _ fun a => ?_
  simp only [twin,Equiv.coe_mulRight,mul_assoc]
  ring

omit [Nonempty I] in
theorem twin_average (s : I → G) (f h : G → ℝ) :
    (𝔼 i, coefficient f h (s i)^2) =
      𝔼 a, 𝔼 g, scalar s (twin f a) g * twin h a g := by
  simp_rw [coefficient_sq]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  unfold coefficient scalar
  rw [expect_comm]
  simp only [expect_mul]

def centered (f : G → ℝ) (g : G) := f g - 𝔼 a, f a

theorem centered_mean (f : G → ℝ) : (𝔼 g, centered f g) = 0 := by
  simp [centered,expect_sub_distrib]

theorem centered_square (f : G → ℝ) : square (centered f) = square f - (𝔼 a, f a)^2 := by
  simp only [centered,square,sub_sq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect,← expect_mul]
  ring

theorem centered_coeff (f h : G → ℝ) (b : G) :
    coefficient (centered f) (centered h) b =
      coefficient f h b - (𝔼 g, f g) * 𝔼 g, h g := by
  have he : (𝔼 a, f (a*b)) = 𝔼 g, f g := Cayley.mean_perm (Equiv.mulRight b) f
  simp only [coefficient,centered,sub_mul,mul_sub,expect_sub_distrib,Fintype.expect_const,
    ← mul_expect,← expect_mul,he,sub_self,sub_zero]

theorem centered_shift (s : I → G) (f : G → ℝ) (g : G) :
    scalar s (centered f) g = scalar s f g - scalar id f g := by
  have he : scalar id f g = 𝔼 u, f u := Cayley.mean_perm (Equiv.mulLeft g) f
  rw [he]
  simp [scalar,centered,expect_sub_distrib]

end
end Multiplicity.Quasirandom

