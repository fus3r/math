import Positioning.LocalMix.Bands

/-! Orthogonality under the uniform group law. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
variable [Fintype X]

def matrix (v u : X → ℂ) (g : G) := pair (shift ρ g v) u

theorem matrix_mode {a : G} {j : ZMod p} {v u : X → ℂ} (h : Mode ρ a u j) :
    Mode (MulAction.toPermHom G G) a (matrix ρ v u) j := by
  funext g
  change pair (shift ρ (a⁻¹*g) v) u = stdAddChar j * pair (shift ρ g v) u
  rw [shift_mul,pair_move,inv_inv,h,pair_right]

theorem norm_pair_symm (v u : X → ℂ) : ‖pair v u‖ = ‖pair u v‖ := by
  have he : pair v u = conj (pair u v) := by
    simp only [pair,map_sum,map_mul,Complex.conj_conj,mul_comm]
  rw [he,Complex.norm_conj]

variable [Fintype G]

theorem matrix_mass {a : G} (ha : a^p = 1) (v u : X → ℂ) :
    mass (matrix ρ v u) = ∑ j : ZMod p, mass (matrix ρ v (band ρ a u j)) := by
  let f := fun j : ZMod p => matrix ρ v (band ρ a u j)
  have he : ∑ j, f j = matrix ρ v u := by
    funext g
    simp only [f,Finset.sum_apply,matrix,← pair_sum_right,band_sum]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← pair_self]
  rw [← he,pair_sum_left]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_sum_right,sum_eq_single j]
  · intro k _ h
    exact (matrix_mode ρ (band_mode ρ ha u j)).orthogonal
      (matrix_mode ρ (band_mode ρ ha u k)) (Ne.symm h)
  · simp

theorem matrix_shift (v u : X → ℂ) (b : G) :
    mass (matrix ρ v (shift ρ b u)) = mass (matrix ρ v u) := by
  refine Fintype.sum_equiv (Equiv.mulLeft b⁻¹) _ _ fun g => ?_
  change ‖pair (shift ρ g v) (shift ρ b u)‖^2 = ‖pair (shift ρ (b⁻¹*g) v) u‖^2
  rw [shift_mul,pair_move ρ b⁻¹,inv_inv]

theorem matrix_bound {a : G} {v u : X → ℂ} (ha : a^p = 1)
    (t : ZMod p → G) (ht : ∀ j, Mode ρ a (shift ρ (t j) u) j) :
    (p:ℝ) * mass (matrix ρ v u) ≤ Fintype.card G * (mass u * mass v) := by
  have he : ∑ j : ZMod p, mass (matrix ρ v (shift ρ (t j) u)) = (p:ℝ)*mass (matrix ρ v u) := by
    simp only [matrix_shift,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← he]
  change ∑ j, ∑ g, ‖pair (shift ρ g v) (shift ρ (t j) u)‖^2 ≤ _
  rw [sum_comm]
  calc
    _ ≤ ∑ g : G, mass u * mass v := by
      refine sum_le_sum fun g _ => ?_
      calc
        _ ≤ ∑ j, mass u * mass (band ρ a (shift ρ g v) (j : ZMod p)) := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_pair_symm]
          simpa only [mass_shift] using (ht j).pair_bound ha (shift ρ g v)
        _ = _ := by rw [← mul_sum,mass_bands ρ ha,mass_shift]
    _ = _ := by simp

end
end Multiplicity.LocalMix
