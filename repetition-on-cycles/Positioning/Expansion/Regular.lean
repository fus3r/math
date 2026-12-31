import Positioning.Expansion.Whole
import Positioning.Multiplicity.Scalar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transfer a uniform displacement bound to the averaged Dirichlet
form of the scalar right-regular walk. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

def regular (G : Type) [Group G] [Fintype G] : Unitary G (EuclideanSpace ℂ G) where
  toFun g := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g).symm
  map_one' := by
    ext x y
    change x (y*1) = x y
    rw [mul_one]
  map_mul' g h := by
    ext x y
    change x (y*(g*h)) = x (y*g*h)
    rw [mul_assoc]

def vector (f : G → ℝ) : EuclideanSpace ℂ G := WithLp.toLp 2 (fun x => (f x:ℂ))

def dirichlet (f : G → ℝ) (s : G) := 𝔼 g, (f (g*s) - f g)^2

theorem regular_cost (f : G → ℝ) (s : G) :
    (cost (regular G) (vector f) s)^2 = Fintype.card G * dirichlet f s := by
  change ‖(regular G) s (vector f) - vector f‖^2 = _
  rw [EuclideanSpace.norm_sq_eq,dirichlet,Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (by positivity)]
  refine sum_congr rfl fun g _ => ?_
  change ‖(f (g*s):ℂ) - (f g:ℂ)‖^2 = _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem total_dirichlet (f : G → ℝ) (hf : (𝔼 g, f g) = 0) :
    (𝔼 s, dirichlet f s) = 2 * 𝔼 g, f g ^ 2 := by
  have he (g : G) : (𝔼 s, (f (g*s) - f g)^2) = (𝔼 s, f s^2) + f g^2 := by
    simp only [sub_sq,expect_add_distrib,expect_sub_distrib,← expect_mul,← mul_expect,
      Fintype.expect_const]
    have ep (a : G → ℝ) : (𝔼 s, a (g*s)) = 𝔼 s, a s :=
      Cayley.mean_perm (Equiv.mulLeft g) a
    rw [ep (fun u => f u ^ 2),ep f,hf,mul_zero,zero_mul,sub_zero]
  unfold dirichlet
  rw [expect_comm]
  simp only [he,expect_add_distrib,Fintype.expect_const,two_mul]

def Uniform (s : I → G) (C : ℝ) :=
  ∀ (f : G → ℝ) (d : ℝ), 0 ≤ d → (∀ i, cost (regular G) (vector f) (s i) ≤ d) →
    ∀ g, cost (regular G) (vector f) g ≤ C*d

theorem poincare {C : ℝ} {s : I → G} (h : Uniform s C)
    (f : G → ℝ) (hf : (𝔼 g, f g) = 0) :
    2 * (𝔼 g, f g ^ 2) ≤ C^2 * Fintype.card I * 𝔼 i, dirichlet f (s i) := by
  let c := cost (regular G) (vector f)
  have hc (g : G) : 0 ≤ c g := norm_nonneg ((regular G) g (vector f) - vector f)
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun j => c (s j)) univ_nonempty
  have hh (g : G) : dirichlet f g ≤ C^2 * dirichlet f (s i) := by
    have hu := h f _ (hc (s i)) (fun j => hi j (mem_univ _)) g
    have he := pow_le_pow_left₀ (hc g) hu 2
    rw [regular_cost,mul_pow,regular_cost,mul_left_comm] at he
    exact le_of_mul_le_mul_left he (by positivity)
  have ht := expect_le_expect (s := univ) (fun g _ => hh g)
  rw [total_dirichlet f hf,Fintype.expect_const] at ht
  refine ht.trans ?_
  rw [mul_assoc,Fintype.expect_eq_sum_div_card,mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => dirichlet f (s j))
    (fun j _ => expect_nonneg (fun _ _ => sq_nonneg _)) (mem_univ i)) (sq_nonneg _)

end
end Multiplicity.Expansion

