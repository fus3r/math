import Positioning.Multiplicity.Dense

/-!
One step of the test-removal induction with a numerical error term.
The split between the sparse and dense portions is allowed to vary with
the slot. Deleted paths have amplitude zero and keep their original mass.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable [Fintype L] [Fintype B] [Fintype J]

def expansion (ρ : Rep G E) (s : B → J → G) (a : B → J → ℝ) (z : E) :=
  avg fun b => avg fun i => a b i • ρ (s b i) z

def through (ρ : Rep G E) (Y : L → G) (s : B → J → G) (a : L → B → J → ℝ)
    (c : L → ℝ) (x : E) :=
  avg fun l => c l • avg fun b => avg fun i => a l b i • ρ ((s b i)⁻¹ * Y l) x

theorem pull (ρ : Rep G E) (Y : L → G) (w : G) (s : B → J → G)
    (z v : E) (c : L → ℝ) (a : L → B → J → ℝ) :
    contribution ρ Y w s z v c a = ⟪z, through ρ Y s a c (ρ w v)⟫ := by
  simp only [through, inner_avg, real_inner_smul_right, ← action, contribution]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => (mul_expect _ _ _).symm

theorem split_walk (ρ : Rep G E) (Y : L → G) (w : G) (s : B → J → G)
    (z v : E) (c : L → ℝ) {a b : L → B → J → ℝ} {d : B → J → ℝ}
    (h : ∀ l r i, d r i = a l r i + b l r i) :
    (𝔼 l, c l * ⟪expansion ρ s d z, ρ (Y l * w) v⟫) =
      contribution ρ Y w s z v c a + contribution ρ Y w s z v c b := by
  simp only [expansion, avg_inner, real_inner_smul_left, action_inner, ← mul_assoc, contribution]
  simp only [← expect_add_distrib, mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun r _ => expect_congr rfl fun l _ =>
    expect_congr rfl fun i _ => by rw [h l]; ring

/-- All estimates needed of the part with few active choices, at this path
length and for the particular list of test values. -/
def Few (ρ : Rep G E) (Y : L → G) (s : B → J → G) (a : L → B → J → ℝ) (f : ℝ) : Prop :=
  ∀ c, Mask Y c → ∀ x : E, ‖x‖ ≤ 1 → ‖through ρ Y s a c x‖ ≤ f

def Many (Y : L → G) (s : B → J → G) (b : L → B → J → ℝ) (p : ℝ) : Prop :=
  (∀ l r i, |b l r i| ≤ 1) ∧
  ∀ r l j, (𝔼 i, collision (s r i) (s r j) (Y l) (b l r i)) ≤ p

variable [Nonempty L] [Nonempty B] [Nonempty J]

theorem remove_step (ρ : Rep G E) (Y : L → G) (w : G) (s : B → J → G)
    {u v z : E} (hv : ‖v‖ ≤ 1) {C : ℝ} (hz : ‖z‖ ≤ C)
    {a b : L → B → J → ℝ} {d : B → J → ℝ} {f p e : ℝ}
    (h : ∀ l r i, d r i = a l r i + b l r i) (hu : u = expansion ρ s d z)
    (hf : Few ρ Y s a f) (hf0 : 0 ≤ f) (hp : Many Y s b p)
    (he : ∀ r i j, testMean ρ v v (nextWord w (s r i) (s r j))
      (fun l => nextTest w (s r i) (s r j) (Y l)) ≤ e) :
    testMean ρ u v w Y ≤ C * (f + Real.sqrt (p+e)) := by
  obtain ⟨c,hc,heq⟩ := score_mask ρ u v w Y
  rw [heq, hu, split_walk ρ Y w s z v c h]
  have h1 : contribution ρ Y w s z v c a ≤ ‖z‖ * f := by
    rw [pull]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hf c hc _ (by simpa using hv : ‖ρ w v‖ ≤ 1)) (norm_nonneg _)))
  have h2 := (le_abs_self _).trans (dense ρ Y w s hv z hc.1 hp.1 hp.2 he)
  refine (add_le_add h1 h2).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_right hz (by positivity)

end
end Multiplicity

