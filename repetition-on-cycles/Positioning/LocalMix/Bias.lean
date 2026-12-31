import Positioning.LocalMix.Split
import Positioning.Cayley.Mean

/-! The scalar input and the first step of nilpotence induction. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
open scoped commutatorElement
variable [Fintype X] [Fintype G] [Fintype I] (s : I → G)

def Bias (p : ℕ) [Fact p.Prime] (s : I → G) (ε : ℝ) :=
  ∀ χ : G → ZMod p, (∀ a b, χ (a*b) = χ a + χ b) →
    ‖(𝔼 i, stdAddChar (χ (s i))) - (𝔼 g, stdAddChar (χ g))‖ ≤ ε

variable {ρ s} {v : X → ℂ} {ε : ℝ}

theorem scalar_estimate (h : Bias p s ε) (hv : ∀ a, Pure ρ p v a) :
    Estimate ρ s ε v := by
  by_cases hz : v = 0
  · subst v
    simp [Estimate,coeff,pair,mass]
  choose χ hχ using hv
  have ha (a b : G) : χ (a*b) = χ a + χ b := by
    apply injective_stdAddChar
    apply smul_left_injective ℂ hz
    dsimp only
    rw [← (hχ _).at_vector,shift_mul,(hχ _).at_vector,shift_smul,(hχ _).at_vector,
      smul_smul,map_add_eq_mul,mul_comm]
  have hc (g : G) : coeff ρ v g = stdAddChar (χ g) * mass v := by
    rw [coeff,(hχ _).at_vector,pair_right,pair_self]
  unfold Estimate
  simp only [hc,← expect_mul,← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mass_pos _)]
  exact mul_le_mul_of_nonneg_right (h _ ha) (mass_pos v)

theorem norm_avg (f : I → ℂ) : ‖𝔼 i, f i‖ ≤ 𝔼 i, ‖f i‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem norm_avg_sq [Nonempty I] (f : I → ℂ) :
    ‖𝔼 i, f i‖^2 ≤ 𝔼 i, ‖f i‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_avg f) _).trans (Cayley.mean_sq _)

end
end Multiplicity.LocalMix
