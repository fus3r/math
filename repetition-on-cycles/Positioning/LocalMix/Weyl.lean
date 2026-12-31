import Positioning.LocalMix.Phase
import Positioning.LocalMix.Haar

/-!
The uniform mean square of a coefficient with a nontrivial scalar
commutator is at most 1/p for unit vectors. This argument uses no
irreducible decomposition or dimension lower bound.
-/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
open scoped commutatorElement
variable [Fintype X] [Fintype G] {ρ} {a b : G} {v u : X → ℂ} {r : ZMod p}

theorem Acts.matrix_bound (ha : a^p = 1) (h : Acts ρ ⁅a,b⁆ u (stdAddChar r))
    (hr : r ≠ 0) (v : X → ℂ) :
    (p:ℝ) * mass (matrix ρ v u) ≤ Fintype.card G * (mass u * mass v) := by
  rw [matrix_mass ρ ha,mul_sum]
  refine le_trans (sum_le_sum (fun j _ =>
    LocalMix.matrix_bound (v := v) ρ ha (fun k : ZMod p => b^((k-j)/r).val)
      ((h.pass a j).all_modes hr (band_mode ρ ha u j)))) ?_
  rw [← mul_sum,← sum_mul,mass_bands ρ ha]

theorem Acts.haar (ha : a^p = 1) (h : Acts ρ ⁅a,b⁆ v (stdAddChar r))
    (hr : r ≠ 0) : (𝔼 g, ‖coeff ρ v g‖^2) ≤ (1/p) * (mass v)^2 := by
  have he : ∑ g, ‖coeff ρ v g‖^2 = mass (matrix ρ v v) :=
    sum_congr rfl fun _ _ => congrArg (· ^ 2) (norm_pair_symm _ _)
  rw [Fintype.expect_eq_sum_div_card,he,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos),sq,
    mul_comm,mul_comm _ (Fintype.card G:ℝ)]
  exact h.matrix_bound ha hr v

theorem Acts.mean_zero (h : Acts ρ a v (stdAddChar r)) (hr : r ≠ 0) :
    (𝔼 g, coeff ρ v g) = 0 := by
  have he : (𝔼 g, coeff ρ v (a*g)) = 𝔼 g, coeff ρ v g :=
    Fintype.expect_equiv (Equiv.mulLeft a) _ _ (fun _ => rfl)
  simp only [coeff,shift_mul,h _,pair_right,← mul_expect] at he
  by_contra hn
  apply injective_stdAddChar.ne hr
  rw [map_zero_eq_one]
  exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)

end
end Multiplicity.LocalMix
