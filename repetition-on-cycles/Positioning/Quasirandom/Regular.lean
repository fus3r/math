import Positioning.Quasirandom.Moment
import Positioning.Expansion.Regular

/-! The second-moment estimate in probability normalization for
right shifts of a real function of mean zero. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G : Type} [Group G] [Fintype G]

def square (f : G → ℝ) : ℝ := 𝔼 g, (f g)^2

def coefficient (f h : G → ℝ) (b : G) : ℝ := 𝔼 g, f (g*b) * h g

theorem vector_norm (f : G → ℝ) :
    ‖vector f‖^2 = Fintype.card G * square f := by
  rw [EuclideanSpace.norm_sq_eq,square,Fintype.expect_eq_sum_div_card,
    mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun g _ => by
    change ‖(f g:ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem vector_zero (f : G → ℝ) (hf : (𝔼 g, f g) = 0)
    (x : EuclideanSpace ℂ G) (hx : ∀ b, regular G b x = x) :
    ⟪vector f,x⟫_ℂ = 0 := by
  have he (g : G) : x g = x 1 := by
    have hu := congrArg (fun z : EuclideanSpace ℂ G => z 1) (hx g)
    change x (1*g) = _ at hu
    rwa [one_mul] at hu
  rw [Fintype.expect_eq_sum_div_card,div_eq_zero_iff] at hf
  have h := hf.resolve_right (by positivity)
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply,vector,WithLp.ofLp_toLp,Complex.conj_ofReal,he,
    ← mul_sum,← Complex.ofReal_sum,h,Complex.ofReal_zero,mul_zero]

theorem vector_coeff (f h : G → ℝ) (b : G) :
    ‖⟪regular G b (vector f),vector h⟫_ℂ‖^2 =
      (Fintype.card G:ℝ)^2 * (coefficient f h b)^2 := by
  have he : ⟪regular G b (vector f),vector h⟫_ℂ =
      ((Fintype.card G * coefficient f h b : ℝ) : ℂ) := by
    rw [PiLp.inner_apply,coefficient,Fintype.expect_eq_sum_div_card,
      mul_div_cancel₀ _ (by positivity),Complex.ofReal_sum]
    refine sum_congr rfl fun g _ => ?_
    change ⟪(f (g*b):ℂ),(h g:ℂ)⟫_ℂ = _
    rw [RCLike.inner_apply,Complex.conj_ofReal,Complex.ofReal_mul,mul_comm]
  rw [he,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

def Small (G : Type) [Group G] [Fintype G] (r : ℝ) : Prop :=
  ∀ f : G → ℝ, (𝔼 g, f g) = 0 → ∀ h : G → ℝ,
    (𝔼 b, (coefficient f h b)^2) ≤ r * (square f * square h)

theorem small {N : Type} [Fintype N] [DecidableEq N] {p : ℕ} [Fact p.Prime]
    (hn : 3 ≤ Fintype.card N) :
    Small (SL N (ZMod p)) (1 / (↑(p-1) : ℝ)) := by
  intro f hf h
  have hu := moment (regular _) _ hn (vector_zero f hf) (vector h)
  simp only [vector_coeff,← mul_sum,vector_norm] at hu
  have hp := Nat.sub_pos_of_lt (Fact.out (p := p.Prime)).one_lt
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ↑(p-1) * (Fintype.card (SL N (ZMod p)):ℝ)^2
    from mul_pos (by exact_mod_cast hp) (by positivity))
  refine le_trans (le_of_eq (mul_assoc _ _ _)) (hu.trans_eq ?_)
  have hp' : (0:ℝ) < ↑(p-1) := by exact_mod_cast hp
  field_simp

end
end Multiplicity.Quasirandom

