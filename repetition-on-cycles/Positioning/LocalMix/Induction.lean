import Positioning.LocalMix.Step
import Mathlib.GroupTheory.Nilpotent

/-!
Scalar bias suffices for groups of bounded nilpotence class and exponent
dividing p. No bound on the size of the group, or on the dimensions of
its representations, enters the error term.
-/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)
open scoped commutatorElement
variable [Fintype X] [Fintype G] [Fintype I] (s : I → G)
variable [Nonempty I] {s} {ε : ℝ}

def error (p : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | d+1 => advance p (error p ε d)

theorem induction_bound (he : ∀ a : G, a^p = 1) (hs : Bias p s ε)
    (d : ℕ) (v : X → ℂ) (h : (⊤ : Subgroup G).lowerCentralSeries (d+1) ≤ kernel ρ v) :
    Estimate ρ s (error p ε d) v := by
  induction d generalizing X with
  | zero =>
    rw [Subgroup.lowerCentralSeries_succ,Subgroup.lowerCentralSeries_zero] at h
    apply split_central he h
    exact fun w hw => scalar_estimate hs (fun a => hw _ (Subgroup.mem_top a))
  | succ d ih =>
    let A := (⊤ : Subgroup G).lowerCentralSeries d
    change ⁅⁅A,⊤⁆,⊤⁆ ≤ kernel ρ v at h
    apply split_central he h
    intro w hw
    by_cases hk : ⁅A,⊤⁆ ≤ kernel ρ w
    · exact (ih ρ w hk).weaken (le_max_left _ _)
    rw [Subgroup.commutator_le] at hk
    push Not at hk
    obtain ⟨a,ha,b,hb,hc⟩ := hk
    obtain ⟨j,hj,hz⟩ := (hw ⁅a,b⁆ (Subgroup.commutator_mem_commutator ha hb)).witness hc
    exact (ih (diag ρ) (lift w) (Pure.squared hw)).descend (he a) hj hz

theorem mixing (he : ∀ a : G, a^p = 1) (hs : Bias p s ε)
    {d : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (d+1) = ⊥) (v : X → ℂ) :
    ‖(𝔼 i, coeff ρ v (s i)) - (𝔼 g, coeff ρ v g)‖ ≤ error p ε d * mass v :=
  induction_bound ρ he hs d v (by rw [h]; exact bot_le)

end
end Multiplicity.LocalMix
