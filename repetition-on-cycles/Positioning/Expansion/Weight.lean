import Positioning.Expansion.Count

/-! Compare the total score against the nontrivial spectral mass.
A frequency that is not safe is charged to its translation energy. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {X : Bool → Mat N (ZMod p)} (w : Freq I N p → ℝ)

def away (w : Freq I N p → ℝ) := weight w (· ≠ 0)

def energy (w : Freq I N p → ℝ) (i : I) := ∑ ℓ, phase ℓ i ^ 2 * w ℓ

theorem charge (hc : Fintype.card I = 47) (hp : 4 < p) (hg : Generates X)
    (ℓ : Freq I N p) : 23 * flag (ℓ ≠ 0) ≤ score X ℓ + 368 * ∑ i, phase ℓ i ^ 2 := by
  have hn := score_nonneg X ℓ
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

theorem weight_flag (P : Freq I N p → Prop) :
    weight w P = ∑ ℓ, flag (P ℓ) * w ℓ := by simp [weight,flag,ite_mul]

theorem lower (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 47) (hp : 4 < p) (hg : Generates X) :
    23 * away w ≤ (∑ ℓ, score X ℓ * w ℓ) + 368 * ∑ i, energy w i := by
  rw [away,weight_flag,mul_sum]
  unfold energy
  rw [sum_comm (f := fun i ℓ => phase ℓ i ^ 2 * w ℓ),mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro ℓ _
  rw [← sum_mul,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (charge hc hp hg ℓ) (hw _)

theorem wins (hw : ∀ ℓ, 0 ≤ w ℓ) (X : Bool → Mat N (ZMod p)) :
    ∑ j : I, weight w (Win X j) ≤ away w := by
  simp only [away,weight]
  rw [sum_comm]
  apply sum_le_sum
  intro ℓ _
  by_cases hh : ∃ j, Win X j ℓ
  · obtain ⟨i,hi⟩ := hh
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj =>
      ite_eq_right (fun h => hj (Win.unique h hi))),ite_eq_left hi,ite_eq_left hi.nonzero]
  push Not at hh
  simp only [hh,ite_false,sum_const_zero]
  split <;> simp [hw]

end
end Multiplicity.Expansion

