import Positioning.Expansion.Winner
import Positioning.Layers.Count

/-! Each nonzero safe frequency contributes at least half the
number of available targets to the sum of success probabilities. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {X : Bool → Mat N (ZMod p)} {ℓ : Freq I N p} {i j : I} {a : Option Bool}

theorem positive (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def toggle (i : I) : Equiv.Perm (I → Bool) where
  toFun s := Function.update s i (!(s i))
  invFun s := Function.update s i (!(s i))
  left_inv s := by simp
  right_inv s := by simp

theorem half (i : I) (P : (I → Bool) → Prop)
    (h : ∀ s, P (Function.update s i true) ∨ P (Function.update s i false)) :
    1/2 ≤ 𝔼 s, flag (P s) := by
  have he (s : I → Bool) : 1 ≤ flag (P s) + flag (P (toggle i s)) := by
    have hh : P s ∨ P (toggle i s) := by
      have e := Function.update_eq_self i s
      change P s ∨ P (Function.update s i (!(s i)))
      cases hs : s i
      · rw [hs] at e
        simpa [e] using (h s).symm
      rw [hs] at e
      simpa [e] using h s
    rcases hh with hh|hh
    · rw [flag_true hh]
      exact le_add_of_nonneg_right (positive _)
    rw [flag_true hh]
    exact le_add_of_nonneg_left (positive _)
  have ht := expect_le_expect (s := univ) (fun s _ => he s)
  rw [Fintype.expect_const,expect_add_distrib,
    Cayley.mean_perm (toggle i) (fun s => flag (P s))] at ht
  linarith

def score (X : Bool → Mat N (ZMod p)) (ℓ : Freq I N p) :=
  ∑ j : I, ∑ a : Option Bool, 𝔼 s, flag (Hit X j a s ℓ)

theorem score_nonneg (X : Bool → Mat N (ZMod p)) (ℓ : Freq I N p) :
    0 ≤ score X ℓ := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      expect_nonneg fun _ _ => positive _

theorem score_lower (hc : Fintype.card I = 47) (hp : 4 < p)
    (hg : Generates X) (hl : ℓ ≠ 0) (hs : Safe ℓ) : 23 ≤ score X ℓ := by
  obtain ⟨i,a,ha⟩ := leader hg hl
  have he : (∑ _j ∈ univ.erase i, (1:ℝ)/2) = 23 := by
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,hc]
    norm_num
  rw [← he]
  refine le_trans (b := ∑ j ∈ univ.erase i, 𝔼 s, flag (Hit X j a s ℓ)) ?_ ?_
  · apply sum_le_sum
    intro j hj
    exact half i _ (win_pair hp ha hs (mem_erase.mp hj).1.symm)
  refine (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ =>
    expect_nonneg fun _ _ => positive _)).trans ?_
  exact sum_le_sum fun j _ => single_le_sum (f := fun b => 𝔼 s, flag (Hit X j b s ℓ))
    (fun _ _ => expect_nonneg fun _ _ => positive _) (mem_univ a)

end
end Multiplicity.Expansion

