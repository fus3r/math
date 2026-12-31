import Positioning.Layers.Sum

/-!
The scalar estimate for bad summands. We retain all edges touching
the bad part, so compressions by additional masks only decrease the
right hand side. No limit in the number of layers is needed.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] [Fintype I] [Nonempty I]
    (σ : I → Equiv.Perm X) (f : X → ℝ) (height : X → ℕ)

def rises (x y : X) := height x < height y

omit [Nonempty I] in
theorem flow_split (hn : ∀ x, 0 ≤ f x) {P Q : X → X → Prop}
    (h : ∀ i x, P x (σ i x) → height x = height (σ i x) → Q x (σ i x)) :
    flow σ f P ≤ flow σ f Q + flow σ f (rises height) +
      flow σ f (fun x y => rises height y x) := by
  unfold flow
  rw [← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hn _) (hn _))
  have hz : ∀ p : Prop, 0 ≤ flag p := by intro p; unfold flag; split <;> norm_num
  by_cases hp : P x (σ i x)
  · rw [flag_true hp]
    rcases lt_trichotomy (height x) (height (σ i x)) with hlt | he | hgt
    · rw [flag_true (show rises height x (σ i x) from hlt)]
      exact (le_add_of_nonneg_left (hz _)).trans (le_add_of_nonneg_right (hz _))
    · rw [flag_true (h i x hp he)]
      exact (le_add_of_nonneg_right (hz _)).trans (le_add_of_nonneg_right (hz _))
    · rw [flag_true (show rises height (σ i x) x from hgt)]
      exact le_add_of_nonneg_left (add_nonneg (hz _) (hz _))
  · rw [flag_false hp]
    exact add_nonneg (add_nonneg (hz _) (hz _)) (hz _)

def loss (ε t r : ℝ) (N : ℕ) :=
  Real.sqrt (ε + t*(N:ℝ)^2 + r) + 2 * Real.sqrt r

variable [Fintype Y] [Fintype D] [Group K] [Fintype K] {s : I → K}
  {ε t r : ℝ} {C : Type*}

theorem bad_bound (hn : ∀ x, 0 ≤ f x) (rev : Equiv.Perm I)
    (hi : ∀ i, σ (rev i) = (σ i)⁻¹)
    (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t)
    (π : X → Y) (P : Y → Prop) (bad : X → Prop)
    (ρ : K →* Equiv.Perm D) (c : Y → X → C) (key : Y → X × X → D)
    (hb : ∀ y, P y → Block σ s (fun x => π x = y) ρ (c y) (key y) t r)
    (hp : ∀ i x, bad x ∨ bad (σ i x) → height x = height (σ i x) → together π P x (σ i x))
    (hr : ∀ x, (𝔼 i, flag (rises height x (σ i x))) ≤ r) :
    flow σ f (fun x y => bad x ∨ bad y) ≤ loss ε t r (support f).card * mass f := by
  refine (flow_split σ f height hn hp).trans ?_
  rw [reverse_flow σ f (rises height) rev hi]
  have hu := crossing σ f (rises height) hr
  refine (add_le_add (add_le_add (diagonal π f σ he hs ht ρ c key hb) hu) hu).trans_eq ?_
  unfold loss
  ring

end
end Multiplicity.Layers

