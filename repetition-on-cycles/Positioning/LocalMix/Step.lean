import Positioning.LocalMix.Bias
import Positioning.LocalMix.Weyl
import Positioning.LocalMix.Diagonal

/-! A nontrivial central commutator allows one descent of the
coefficient estimate through the squared coefficient. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
open scoped commutatorElement
variable [Fintype X] [Fintype G] [Fintype I] (s : I → G)
variable {ρ s} {v : X → ℂ} {ε δ : ℝ} {a b : G} {j : ZMod p}

def advance (p : ℕ) (δ : ℝ) := max δ (Real.sqrt (δ+1/p))

theorem Estimate.weaken (h : Estimate ρ s δ v) (he : δ ≤ ε) : Estimate ρ s ε v :=
  le_trans h (mul_le_mul_of_nonneg_right he (mass_pos _))

theorem Estimate.mean_sq (h : Estimate (diag ρ) s δ (lift v)) :
    (𝔼 i, ‖coeff ρ v (s i)‖^2) - (𝔼 g, ‖coeff ρ v g‖^2) ≤ δ * mass v ^ 2 := by
  unfold Estimate at h
  simp only [coeff_lift,← Complex.ofReal_expect,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mass_lift] at h
  exact (le_abs_self _).trans h

theorem Estimate.descend [Nonempty I] (ha : a^p = 1) (hj : j ≠ 0)
    (hz : Acts ρ ⁅a,b⁆ v (stdAddChar j)) (h : Estimate (diag ρ) s δ (lift v)) :
    Estimate ρ s (advance p δ) v := by
  have he : (𝔼 i, ‖coeff ρ v (s i)‖^2) ≤ (δ + 1/p) * mass v ^ 2 := by
    rw [add_mul]
    exact (sub_le_iff_le_add.mp h.mean_sq).trans (add_le_add_right (hz.haar ha hj) _)
  have hu := Real.le_sqrt_of_sq_le ((norm_avg_sq (fun i => coeff ρ v (s i))).trans he)
  rw [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (mass_pos _)] at hu
  unfold Estimate
  rw [hz.mean_zero hj,sub_zero]
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mass_pos _))

omit [Fintype X] [Fintype G] in
theorem Pure.squared {D : Subgroup G} (h : ∀ a ∈ D, Pure ρ p v a) :
    D ≤ kernel (diag ρ) (lift v) := by
  intro a ha
  obtain ⟨j,hj⟩ := h a ha
  exact hj.diag

end
end Multiplicity.LocalMix
