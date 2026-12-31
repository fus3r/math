import Positioning.Layers.Square
import Positioning.Layers.Orbit

/-!
Symmetric square bound on one parent. On the off-diagonal part
the two identical translations drop out, leaving only the action
of the scalar core on displacements.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] (c : X → Y) (f : X → ℝ)

theorem far_mass : mass (far c f) ≤ (mass f)^2 := by
  unfold mass
  rw [Fintype.sum_prod_type,sq (∑ x, f x ^ 2),sum_mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  unfold far
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]; positivity
  · rw [mul_pow]

theorem far_small : (support (far c f)).card ≤ (support f).card ^ 2 := by
  rw [sq,← card_product]
  apply card_le_card
  rintro ⟨x,z⟩ hh
  rw [mem_support,far] at hh
  rw [mem_product,mem_support,mem_support]
  split at hh
  · contradiction
  · exact mul_ne_zero_iff.mp hh

variable [Fintype I] (σ : I → Equiv.Perm X)

theorem near_mean {r : ℝ} (h : ∀ x y, f x ≠ 0 → f y ≠ 0 →
    (𝔼 i, flag (c (σ i x) = c y)) ≤ r) :
    (𝔼 i, ∑ x, ∑ y, near c f (σ i) x y) ≤ r * mass f ^ 2 := by
  simp_rw [expect_sum_comm,near,← mul_expect]
  unfold mass
  rw [sq (∑ x, f x ^ 2),sum_mul_sum,mul_comm]
  simp only [sum_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : f y = 0
  · simp [hy]
  exact mul_le_mul_of_nonneg_left (h x y hx hy) (by positivity)

variable [Fintype D] [Group K] [Fintype K] [Nonempty I]
  (ρ : K →* Equiv.Perm D) (key : X × X → D) {s : I → K} {ε t : ℝ}

theorem far_mean (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t)
    (hu : ∀ z, far c f z ≠ 0 → Sparse ρ t (key z))
    (hk : ∀ i z, far c f z ≠ 0 → far c f (twice (σ i) z) ≠ 0 →
      key (twice (σ i) z) = ρ (s i) (key z)) :
    (𝔼 i, ∑ z, far c f z * far c f (twice (σ i) z)) ≤
      (ε + t*((support f).card:ℝ)^2) * mass f ^ 2 := by
  have ha : ∀ d, pack key (far c f) d ≠ 0 → Sparse ρ t d := by
    intro d hd
    obtain ⟨z,rfl,hz⟩ := pack_witness _ _ hd
    exact hu _ hz
  have hh := orbit_bound ρ he hs ht (pack_nonneg key (far c f)) ha
  have hc : ((support (pack key (far c f))).card:ℝ) ≤ ((support f).card:ℝ)^2 := by
    exact_mod_cast (pack_small key (far c f)).trans (far_small c f)
  rw [pack_mass] at hh
  refine le_trans ?_ (hh.trans (mul_le_mul
    (add_le_add_right (mul_le_mul_of_nonneg_left hc ht) _) (far_mass c f)
    (mass_pos _) (by positivity)))
  exact expect_le_expect fun i _ => pack_step key (far c f) (twice (σ i)) (ρ (s i)) (hk i)

end
end Multiplicity.Layers

