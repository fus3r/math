import Positioning.LocalMix.Frequency

/-! Decomposing inner products and squared norms by cyclic frequency. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (ρ : G →* Equiv.Perm X)

theorem shift_band (a b : G) (v : X → ℂ) (j : ZMod p) (z : ℂ)
    (h : ∀ t : ZMod p, shift ρ a (shift ρ (b^t.val) v) = z • shift ρ (b^t.val) v) :
    shift ρ a (band ρ b v j) = z • band ρ b v j := by
  funext x
  change band ρ b v j (ρ a⁻¹ x) = z * band ρ b v j x
  unfold band
  rw [mul_expect]
  apply expect_congr rfl
  intro t _
  have he : shift ρ (b^t.val) v (ρ a⁻¹ x) = z * shift ρ (b^t.val) v x := congrFun (h t) x
  rw [he,mul_left_comm]

variable [Fintype X] {ρ} {a b : G} {v u : X → ℂ} {j : ZMod p}

theorem Mode.isolate (ha : a^p = 1) (h : Mode ρ a u j) (v : X → ℂ) :
    pair u v = pair u (band ρ a v j) := by
  conv_lhs => arg 2; rw [← band_sum (p := p) ρ a v]
  rw [pair_sum_right,sum_eq_single j]
  · intro k _ hk; exact h.orthogonal (band_mode _ ha _ k) (Ne.symm hk)
  · simp

theorem Mode.isolate_left (ha : a^p = 1) (h : Mode ρ a v j) (u : X → ℂ) :
    pair u v = pair (band ρ a u j) v := by
  conv_lhs => arg 1; rw [← band_sum (p := p) ρ a u]
  rw [pair_sum_left,sum_eq_single j]
  · intro k _ hk; exact (band_mode _ ha _ k).orthogonal h hk
  · simp

theorem pair_bands (ρ : G →* Equiv.Perm X) (ha : a^p = 1) (v w : X → ℂ) :
    pair v w = ∑ j : ZMod p, pair (band ρ a v j) (band ρ a w j) := by
  conv_lhs => arg 1; rw [← band_sum (p := p) ρ a v]
  rw [pair_sum_left]
  exact sum_congr rfl fun j _ => (band_mode _ ha v j).isolate ha _

theorem mass_bands (ρ : G →* Equiv.Perm X) (ha : a^p = 1) (v : X → ℂ) :
    (∑ j : ZMod p, mass (band ρ a v j)) = mass v := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← pair_self]
  exact (pair_bands _ ha _ _).symm

theorem coeff_bands (ha : a^p = 1) (h : ∀ j : ZMod p, ∀ g,
    Mode ρ a (shift ρ g (band ρ a v j)) j) (g : G) :
    ∑ j : ZMod p, coeff ρ (band ρ a v j) g = coeff ρ v g := by
  simp only [coeff,← fun j => (h j g).isolate_left ha v,← pair_sum_right,
    ← shift_sum,band_sum]

theorem Mode.pair_bound (ha : a^p = 1) (h : Mode ρ a u j) (v : X → ℂ) :
    ‖pair u v‖^2 ≤ mass u * mass (band ρ a v j) := by
  rw [h.isolate ha v]; exact LocalMix.pair_bound _ _

end
end Multiplicity.LocalMix
