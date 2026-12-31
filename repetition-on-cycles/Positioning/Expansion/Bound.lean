import Positioning.Expansion.Weight
import Positioning.Multiplicity.Hilbert

/-! A dimension-free bound on the nontrivial spectral mass from
translation energies and bounded changes of frequency. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {X : Bool → Mat N (ZMod p)} (w : Freq I N p → ℝ)

theorem score_eq (X : Bool → Mat N (ZMod p)) :
    ∑ ℓ, score X ℓ * w ℓ = ∑ j : I, ∑ a : Option Bool, 𝔼 s, weight w (Hit X j a s) := by
  simp only [score,sum_mul,expect_mul,weight_flag,expect_sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

theorem upper (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 47) (d : ℝ)
    (h : ∀ j a s, weight w (Hit X j a s) ≤ 2 * weight w (Win X j) + 2*d^2) :
    (∑ ℓ, score X ℓ * w ℓ) ≤ 6 * away w + 282*d^2 := by
  rw [score_eq]
  refine (sum_le_sum (fun j _ => sum_le_sum (fun a _ => expect_bound (h j a)))).trans ?_
  simp only [sum_const,card_univ,Fintype.card_option,Fintype.card_bool,nsmul_eq_mul,
    ← mul_sum,sum_add_distrib,hc]
  push_cast
  linarith [wins w hw X]

theorem away_bound (hw : ∀ ℓ, 0 ≤ w ℓ) (hc : Fintype.card I = 47) (hp : 4 < p)
    (hg : Generates X) (d : ℝ) (he : ∀ i, energy w i ≤ d^2)
    (h : ∀ j a s, weight w (Hit X j a s) ≤ 2 * weight w (Win X j) + 2*(188*d)^2) :
    4 * away w ≤ (2000*d)^2 := by
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_const,card_univ,hc,nsmul_eq_mul] at hh
  push_cast at hh
  linarith [lower w hw hc hp hg,upper w hw hc _ h,sq_nonneg d]

theorem active_bound (hw : ∀ ℓ, 0 ≤ w ℓ) (v : Column I N p) :
    (∑ ℓ, gap (ℓ v)^2 * w ℓ) ≤ 4 * away w := by
  rw [away,weight,mul_sum]
  apply sum_le_sum
  intro ℓ _
  by_cases hn : ℓ = 0
  · simp [hn]
  rw [ite_eq_left hn]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [gap_le (ℓ v),show 0 ≤ gap (ℓ v) from norm_nonneg _]) (hw ℓ)

end
end Multiplicity.Expansion

