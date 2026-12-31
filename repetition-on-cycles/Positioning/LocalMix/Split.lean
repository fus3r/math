import Positioning.LocalMix.Kernel

/-!
Iterate cyclic splitting over a central subgroup modulo the kernel.
Additivity of energy keeps the error independent of the number of
pieces.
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

def Estimate (δ : ℝ) (v : X → ℂ) :=
  ‖(𝔼 i, coeff ρ v (s i)) - (𝔼 g, coeff ρ v g)‖ ≤ δ * mass v

variable {ρ s} {v : X → ℂ} {a : G} {A : Subgroup G} {δ : ℝ}

theorem merge (ha : a ∈ A) (he : a^p = 1) (hc : ⁅A,⊤⁆ ≤ kernel ρ v)
    (h : ∀ j : ZMod p, Estimate ρ s δ (band ρ a v j)) : Estimate ρ s δ v := by
  let e := fun j : ZMod p => (𝔼 i, coeff ρ (band ρ a v j) (s i)) -
      (𝔼 g, coeff ρ (band ρ a v j) g)
  have heq : ∑ j, e j = (𝔼 i, coeff ρ v (s i)) - (𝔼 g, coeff ρ v g) := by
    unfold e
    rw [sum_sub_distrib,← expect_sum_comm,← expect_sum_comm]
    simp only [coeff_bands he (fun j g => central_band ha he hc j g)]
  unfold Estimate
  rw [← heq]
  refine (norm_sum_le _ e).trans ((sum_le_sum (fun j _ => h j)).trans_eq ?_)
  rw [← mul_sum,mass_bands ρ he]

theorem split_finitely (he : ∀ a : G, a^p = 1) (D : Finset G) (hD : ∀ a ∈ D, a ∈ A)
    (hc : ⁅A,⊤⁆ ≤ kernel ρ v)
    (h : ∀ w, kernel ρ v ≤ kernel ρ w → (∀ a ∈ D, Pure ρ p w a) →
      (∀ a, Pure ρ p v a → Pure ρ p w a) → Estimate ρ s δ w) : Estimate ρ s δ v := by
  induction D using Finset.induction_on generalizing v with
  | empty => exact h v le_rfl (by simp) (fun _ => id)
  | @insert a D ha ih =>
    rw [forall_mem_insert] at hD
    refine merge hD.1 (he a) hc fun j => ?_
    have ht := kernel_band ρ v a j
    refine ih hD.2 (hc.trans ht) ?_
    intro w hw hd hs
    apply h w (ht.trans hw)
    · rw [forall_mem_insert]
      exact ⟨hs _ ⟨j,central_band hD.1 (he a) hc j⟩,hd⟩
    · exact fun b hb => hs _ (hb.pass _ _)

theorem split_central (he : ∀ a : G, a^p = 1) (hc : ⁅A,⊤⁆ ≤ kernel ρ v)
    (h : ∀ w, (∀ a ∈ A, Pure ρ p w a) → Estimate ρ s δ w) : Estimate ρ s δ v := by
  apply split_finitely he (univ.filter (· ∈ A)) (by simp) hc
  intro w _ hw _
  exact h w fun a ha => hw a (mem_filter.mpr ⟨mem_univ _,ha⟩)

end
end Multiplicity.LocalMix
