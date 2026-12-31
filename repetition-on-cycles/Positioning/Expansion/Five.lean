import Positioning.Expansion.Target
import Positioning.Expansion.Bound
import Positioning.Expansion.Tight

/-! Spectral mass bound on a column with five entries. -/
namespace Multiplicity.Expansion.Six
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {X : Bool → Mat N (ZMod p)} (w : Freq I N p → ℝ)

theorem charge (hc : Fintype.card I = 5) (hp : 4 < p) (hg : Generates X)
    (ℓ : Freq I N p) : 2 * flag (ℓ ≠ 0) ≤ score X ℓ + 32 * ∑ i, phase ℓ i ^ 2 := by
  have hn : 0 ≤ score X ℓ := sum_nonneg fun _ _ => expect_nonneg fun _ _ => positive _
  have ha : 0 ≤ ∑ i, phase ℓ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  by_cases hl : ℓ ≠ 0
  · rw [flag_true hl]
    by_cases hs : Safe ℓ
    · linarith [score_lower hc hp hg hl hs]
    unfold Safe at hs
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    have hu := single_le_sum (f := fun i => phase ℓ i ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    nlinarith
  rw [flag_false hl]
  linarith

theorem lower (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 5) (hp : 4 < p) (hg : Generates X) :
    2 * away w ≤ (∑ ℓ, score X ℓ * w ℓ) + 32 * ∑ i, energy w i := by
  rw [away,weight_flag,mul_sum]
  unfold energy
  rw [sum_comm (f := fun i ℓ => phase ℓ i ^ 2 * w ℓ),mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ℓ _
  rw [← sum_mul,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (charge hc hp hg ℓ) (hw _)

theorem score_eq (X : Bool → Mat N (ZMod p)) :
    ∑ ℓ, score X ℓ * w ℓ = ∑ j : I, 𝔼 s, weight w (Hit X j s) := by
  simp only [score,sum_mul,expect_mul,weight_flag,expect_sum_comm]
  rw [sum_comm]

theorem upper (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 5) (d : ℝ)
    (h : ∀ j s, weight w (Hit X j s) ≤ (3/2) * weight w (Win X j) + 3*d^2) :
    (∑ ℓ, score X ℓ * w ℓ) ≤ (3/2) * away w + 15*d^2 := by
  rw [score_eq]
  refine (sum_le_sum (fun j _ => expect_bound (h j))).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,hc,nsmul_eq_mul]
  push_cast
  linarith [wins w hw X]

theorem away_bound (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 5) (hp : 4 < p)
    (hg : Generates X) (d : ℝ) (he : ∀ i, energy w i ≤ d^2)
    (h : ∀ j s, weight w (Hit X j s) ≤ (3/2) * weight w (Win X j) + 3*(60*d)^2) :
    4 * away w ≤ (660*d)^2 := by
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_const,card_univ,hc,nsmul_eq_mul] at hh
  push_cast at hh
  linarith [lower w hw hc hp hg,upper w hw hc _ h,sq_nonneg d]

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable (U : Abelian (Column I N p) G) (π : Unitary G E) (x : E) {d : ℝ}

theorem relative (hc : Fintype.card I = 5) (hp : 4 < p) (hg : Generates X)
    (hd : 0 ≤ d) (he : ∀ i, ‖π (U.map (Pi.single i 1)) x - x‖ ≤ d)
    (h : ∀ j s, ∃ g : G,
      (∀ v, g * U.map v = U.map (change X j s v) * g) ∧
      ‖π g x - x‖ ≤ 60*d) (v : Column I N p) : ‖π (U.map v) x - x‖ ≤ 660*d := by
  let w : Freq I N p → ℝ := U.mass π x
  have hw (ℓ) : 0 ≤ w ℓ := sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),U.displacement π p]
  refine (active_bound w hw v).trans (away_bound w hw hc hp hg d ?_ ?_)
  · intro i
    change (∑ ℓ : Freq I N p, gap (ℓ (Pi.single i 1))^2 * U.mass π x ℓ) ≤ _
    rw [← U.displacement]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) 2
  intro j s
  obtain ⟨g,ha,hb⟩ := h j s
  exact (U.transport_tight π (Win X j) g _ ha x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num)))

end
end Multiplicity.Expansion.Six

