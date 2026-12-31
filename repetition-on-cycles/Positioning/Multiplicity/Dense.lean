import Positioning.Multiplicity.Cross

/-!
Comparison of the two conditional walks in multiplicity.tex §9.
The choice of active paths can depend on the slot. There is no factor
for the number of equality patterns of the different slots.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable [Fintype L] [Nonempty L] [Fintype J] [Nonempty J]

omit [Nonempty L] [Nonempty J] in
theorem switch_three (f : L → J → J → ℝ) :
    (𝔼 l, 𝔼 i, 𝔼 j, f l i j) = 𝔼 i, 𝔼 j, 𝔼 l, f l i j := by
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

/-- Average the cross terms, splitting off the coincident images. -/
theorem conditional_energy (ρ : Rep G E) (Y : L → G) (w : G) (s : J → G)
    {v : E} (hv : ‖v‖ ≤ 1) {a : L → J → ℝ} (ha : ∀ l j, |a l j| ≤ 1)
    {p e : ℝ} (hp : ∀ l j, (𝔼 i, collision (s i) (s j) (Y l) (a l i)) ≤ p)
    (he : ∀ i j, testMean ρ v v (nextWord w (s i) (s j))
      (fun l => nextTest w (s i) (s j) (Y l)) ≤ e) :
    (𝔼 l, ‖avg (fun i => a l i • ρ ((s i)⁻¹ * Y l * w) v)‖^2) ≤ p + e := by
  simp only [avg_sq]
  calc
    _ ≤ 𝔼 l, 𝔼 i, 𝔼 j,
        (collision (s i) (s j) (Y l) (a l i) +
         score ρ v v (nextWord w (s i) (s j)) (nextTest w (s i) (s j) (Y l))) :=
      expect_le_expect fun l _ => expect_le_expect fun i _ => expect_le_expect fun j _ =>
        cross_bound ρ hv _ _ _ _ (ha l i) (ha l j)
    _ ≤ _ := by
      simp only [expect_add_distrib]
      apply add_le_add
      · exact expect_bound fun l => by rw [expect_comm]; exact expect_bound (hp l)
      · rw [switch_three]
        exact expect_bound fun i => expect_bound (he i)

theorem conditional_bound (ρ : Rep G E) (Y : L → G) (w : G) (s : J → G)
    {v : E} (hv : ‖v‖ ≤ 1) (z : E) {c : L → ℝ} (hc : ∀ l, |c l| ≤ 1)
    {a : L → J → ℝ} (ha : ∀ l j, |a l j| ≤ 1) {p e : ℝ}
    (hp : ∀ l j, (𝔼 i, collision (s i) (s j) (Y l) (a l i)) ≤ p)
    (he : ∀ i j, testMean ρ v v (nextWord w (s i) (s j))
      (fun l => nextTest w (s i) (s j) (Y l)) ≤ e) :
    |𝔼 l, c l * 𝔼 i, a l i * ⟪z, ρ ((s i)⁻¹ * Y l * w) v⟫| ≤ ‖z‖ * Real.sqrt (p+e) := by
  have h := conditional_energy ρ Y w s hv ha hp he
  have h0 := (expect_nonneg fun l _ => sq_nonneg _).trans h
  have ht := (cs_avg (f := fun l => avg (fun i => a l i • ρ ((s i)⁻¹ * Y l * w) v))
    z hc).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  simp only [inner_avg, real_inner_smul_right] at ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt h0]
  exact ht

variable [Fintype B] [Nonempty B]

/-- Pull a test through a weighted average over a base and independent
duplicate indices. The arguments in the induction term are explicit. -/
def contribution (ρ : Rep G E) (Y : L → G) (w : G) (s : B → J → G)
    (z v : E) (c : L → ℝ) (a : L → B → J → ℝ) : ℝ :=
  𝔼 b, 𝔼 l, c l * 𝔼 i, a l b i * ⟪z, ρ ((s b i)⁻¹ * Y l * w) v⟫

theorem dense (ρ : Rep G E) (Y : L → G) (w : G) (s : B → J → G)
    {v : E} (hv : ‖v‖ ≤ 1) (z : E) {c : L → ℝ} (hc : ∀ l, |c l| ≤ 1)
    {a : L → B → J → ℝ} (ha : ∀ l b j, |a l b j| ≤ 1) {p e : ℝ}
    (hp : ∀ b l j, (𝔼 i, collision (s b i) (s b j) (Y l) (a l b i)) ≤ p)
    (he : ∀ b i j, testMean ρ v v (nextWord w (s b i) (s b j))
      (fun l => nextTest w (s b i) (s b j) (Y l)) ≤ e) :
    |contribution ρ Y w s z v c a| ≤ ‖z‖ * Real.sqrt (p+e) :=
  expect_abs fun b => conditional_bound ρ Y w (s b) hv z hc
    (a := fun l => a l b) (fun l => ha l b) (hp b) (he b)

end
end Multiplicity

