import Positioning.Models.Moves

/-! Testing a finite flow on the representatives of a fixed support.
The number of points of that support controls the error. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Layers

variable {B X I : Type} [Fintype X] [Fintype I] (s : Finset B) (z : B → X) (w : B → ℝ)

def spread (x : X) := ∑ b ∈ s, if z b = x then w b else 0

omit [Fintype X] in
theorem spread_sum (f : X → ℝ) [Fintype X] :
    ∑ x, spread s z w x * f x = ∑ b ∈ s, w b * f (z b) := by
  simp only [spread,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

omit [Fintype X] in
theorem spread_pos (hw : ∀ b, 0 ≤ w b) (x : X) : 0 ≤ spread s z w x :=
  sum_nonneg fun _ _ => ite_nonneg (hw _) le_rfl

theorem spread_card : (Layers.support (spread s z w)).card ≤ s.card := by
  refine le_trans (card_le_card (show Layers.support (spread s z w) ⊆ s.image z from ?_)) card_image_le
  intro x hx
  by_contra hn
  exact mem_support.mp hx (sum_eq_zero fun b hb => ite_eq_right fun e => hn (mem_image.mpr ⟨b,hb,e⟩))

theorem spread_mass (hi : Set.InjOn z s) :
    mass (spread s z w) = ∑ b ∈ s, (w b)^2 := by
  simp only [mass,sq]
  rw [spread_sum]
  refine sum_congr rfl fun b hb => congrArg (w b * ·) ?_
  rw [spread,sum_eq_single_of_mem b hb,ite_eq_left rfl]
  exact fun c hc h => ite_eq_right fun e => h (hi hc hb e)

theorem abs_mean (f : I → ℝ) : |𝔼 i, f i| ≤ 𝔼 i, |f i| := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem spread_flow (σ : I → Equiv.Perm X) (P : X → X → Prop)
    (r : I → B → B → ℝ) (hw : ∀ b, 0 ≤ w b) (hr : ∀ i b c, |r i b c| ≤ w b * w c)
    (h : ∀ i b, b ∈ s → ∀ c ∈ s, r i b c ≠ 0 → σ i (z b) = z c ∧ P (z b) (z c)) :
    |𝔼 i, ∑ b ∈ s, ∑ c ∈ s, r i b c| ≤ flow σ (spread s z w) P := by
  refine (abs_mean _).trans (expect_le_expect fun i _ => ?_)
  simp only [mul_assoc]
  rw [spread_sum s z w (fun x => spread s z w (σ i x) * flag (P x (σ i x)))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b hb => ?_)
  simp only [spread,sum_mul,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c hc => ?_)
  by_cases hh : r i b c = 0
  · rw [hh,abs_zero]
    have hn : ∀ p : Prop, 0 ≤ flag p := by intro p; unfold flag; split <;> simp
    exact mul_nonneg (hw _) (mul_nonneg (ite_nonneg (hw _) le_rfl) (hn _))
  obtain ⟨he,hp⟩ := h i b hb c hc hh
  rw [he,ite_eq_left rfl,flag_true hp,mul_one]
  exact hr _ _ _

end
end Multiplicity.Models

