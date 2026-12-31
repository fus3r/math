import Positioning.Layers.Block
import Positioning.Layers.Crossing

/-! Addition over disjoint blocks with no dependence on the height. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] (π : X → Y) (f : X → ℝ)

def piece (y : Y) (x : X) := if π x = y then f x else 0

omit [Fintype X] in
theorem piece_mem {x : X} {y : Y} (h : piece π f y x ≠ 0) : π x = y := by
  by_contra hn
  exact h (ite_eq_right hn)

theorem piece_support (y : Y) : (support (piece π f y)).card ≤ (support f).card := by
  apply card_le_card
  intro x hx
  rw [mem_support] at hx ⊢
  exact fun h => hx (by simp [piece,h])

variable [Fintype Y]

theorem piece_mass : ∑ y, mass (piece π f y) = mass f := by
  unfold mass
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (π x)]
  · simp [piece]
  · intro j _ hj
    simp [piece,Ne.symm hj]
  · simp

def together (P : Y → Prop) (x z : X) := P (π x) ∧ π x = π z

variable [Fintype I] (σ : I → Equiv.Perm X)

theorem together_eq (P : Y → Prop) :
    flow σ f (together π P) = ∑ y with P y, 𝔼 i, edge σ (piece π f y) i := by
  unfold flow
  rw [← expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  unfold edge
  rw [sum_comm (s := univ.filter P)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_filter,sum_eq_single (π x)]
  · by_cases hp : P (π x) <;> by_cases he : π (σ i x) = π x <;>
      simp [piece,together,hp,he,flag,Ne.symm]
  · intro j _ hj
    simp [piece,Ne.symm hj]
  · simp

variable [Nonempty I] [Fintype D] [Group K] [Fintype K] {s : I → K}
  {P : Y → Prop} {ε t r : ℝ} {C : Type*}

theorem diagonal (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t)
    (ρ : K →* Equiv.Perm D) (c : Y → X → C) (key : Y → X × X → D)
    (hb : ∀ y, P y → Block σ s (fun x => π x = y) ρ (c y) (key y) t r) :
    flow σ f (together π P) ≤ Real.sqrt (ε + t*((support f).card:ℝ)^2 + r) * mass f := by
  rw [together_eq,← piece_mass π f,mul_sum]
  let a := Real.sqrt (ε + t*((support f).card:ℝ)^2 + r)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset P univ)
    (f := fun y => a * mass (piece π f y)) (fun _ _ _ =>
      mul_nonneg (Real.sqrt_nonneg _) (mass_pos _)))
  refine sum_le_sum fun y hy => ((hb y (mem_filter.mp hy).2).bound he hs ht (piece π f y)
    (fun _ => piece_mem π f)).trans (mul_le_mul_of_nonneg_right ?_ (mass_pos _))
  apply Real.sqrt_le_sqrt
  have hc := piece_support π f y
  gcongr

end
end Multiplicity.Layers

