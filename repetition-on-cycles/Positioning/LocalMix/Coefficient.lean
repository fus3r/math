import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Positivity

/-!
Finite permutation coefficients used in the two local estimates of
multiplicity.tex. Taking the absolute square makes a central phase
invisible, so induction on nilpotence class suffices for the nonlinear
part. All inner products in this directory use counting measure.
-/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

variable (ρ : G →* Equiv.Perm X)

def shift (g : G) (v : X → ℂ) : X → ℂ := fun x => v (ρ g⁻¹ x)

@[simp] theorem shift_one (v : X → ℂ) : shift ρ 1 v = v := by ext; simp [shift]

theorem shift_mul (g h : G) (v : X → ℂ) :
    shift ρ (g*h) v = shift ρ g (shift ρ h v) := by
  ext; simp [shift]

theorem shift_smul (g : G) (v : X → ℂ) (z : ℂ) :
    shift ρ g (z • v) = z • shift ρ g v := rfl

theorem shift_sum [Fintype I] (g : G) (v : I → X → ℂ) :
    shift ρ g (∑ i, v i) = ∑ i, shift ρ g (v i) := by
  funext x; simp only [shift,Finset.sum_apply]

theorem shift_cancel (g : G) (v : X → ℂ) : shift ρ g (shift ρ g⁻¹ v) = v := by
  rw [← shift_mul,mul_inv_cancel,shift_one]

variable [Fintype X]

def mass (v : X → ℂ) : ℝ := ∑ x, ‖v x‖^2

def pair (v w : X → ℂ) : ℂ := ∑ x, conj (v x) * w x

def coeff (v : X → ℂ) (g : G) := pair v (shift ρ g v)

theorem mass_pos (v : X → ℂ) : 0 ≤ mass v := sum_nonneg fun _ _ => sq_nonneg _

theorem mass_shift (g : G) (v : X → ℂ) : mass (shift ρ g v) = mass v :=
  Equiv.sum_comp (ρ g⁻¹) (fun x => ‖v x‖^2)

theorem pair_shift (g : G) (v w : X → ℂ) :
    pair (shift ρ g v) (shift ρ g w) = pair v w :=
  Equiv.sum_comp (ρ g⁻¹) (fun x => conj (v x) * w x)

theorem pair_move (g : G) (v w : X → ℂ) :
    pair (shift ρ g v) w = pair v (shift ρ g⁻¹ w) := by
  rw [← pair_shift ρ g v (shift ρ g⁻¹ w),shift_cancel]

theorem pair_self (v : X → ℂ) : pair v v = (mass v : ℂ) := by
  simp only [mass,pair,Complex.conj_mul',Complex.ofReal_sum,Complex.ofReal_pow]

theorem pair_left (v w : X → ℂ) (z : ℂ) : pair (z • v) w = conj z * pair v w := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum,mul_assoc]

theorem pair_right (v w : X → ℂ) (z : ℂ) : pair v (z • w) = z * pair v w := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm z]

theorem pair_sum_left [Fintype I] (v : I → X → ℂ) (w : X → ℂ) :
    pair (∑ i, v i) w = ∑ i, pair (v i) w := by
  simp only [pair,Finset.sum_apply,map_sum,sum_mul]
  rw [sum_comm]

theorem pair_sum_right [Fintype I] (v : X → ℂ) (w : I → X → ℂ) :
    pair v (∑ i, w i) = ∑ i, pair v (w i) := by
  simp only [pair,Finset.sum_apply,mul_sum]
  rw [sum_comm]

theorem pair_bound (v w : X → ℂ) : ‖pair v w‖^2 ≤ mass v * mass w := by
  have he := norm_sum_le univ (fun x => conj (v x) * w x)
  simp only [norm_mul,RCLike.norm_conj] at he
  exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun x => ‖v x‖) (fun x => ‖w x‖))

end
end Multiplicity.LocalMix
