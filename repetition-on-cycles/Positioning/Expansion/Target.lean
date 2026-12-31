import Positioning.Expansion.Merged

/-! Four possible targets, each successful on at least half the bit
assignments. The bit to flip depends on the original frequency. -/
namespace Multiplicity.Expansion.Six
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {X : Bool → Mat N (ZMod p)} {ℓ : Freq I N p} {i j : I} {a : Option Bool}

omit [Fintype I] in
theorem win_pair (hp : 4 < p) (h : Leads X ℓ i a) (hs : Safe ℓ) (hne : i ≠ j) (s : Bits I) :
    Hit X j (Function.update s (a,i) true) ℓ ∨ Hit X j (Function.update s (a,i) false) ℓ := by
  rcases h with ⟨rfl,hi,hm⟩|⟨b,w,rfl,hw,hm⟩
  · have he (r : Bool)
        (hh : phase ℓ i < phase ((change X j (Function.update s (none,i) r)).dualMap ℓ) j) :
        Hit X j (Function.update s (none,i) r) ℓ := by
      refine .inl ⟨hi.trans hh,fun k hk => ?_⟩
      change gap ((change X j (Function.update s (none,i) r)).dualMap ℓ (Pi.single k 1)) < _
      rw [unchanged _ _ _ _ hk]
      exact (hm k).trans_lt hh
    by_contra! hn
    have hu := gap_triangle ((4:ℕ) • ℓ (Pi.single i 1))
      ((change X j (Function.update s (none,i) false)).dualMap ℓ (Pi.single j 1))
    have ht := difference hne X none s ℓ 1
    rw [mul_one,show Frames.coeff X none = 1 from rfl] at ht
    rw [← ht] at hu
    exact (gap_four hi (hs i)).not_ge (hu.trans (by
      rw [two_mul]; exact add_le_add (le_of_not_gt (mt (he true) hn.1))
        (le_of_not_gt (mt (he false) hn.2))))
  · have he (r : Bool)
        (hh : (change X j (Function.update s (some b,i) r)).dualMap ℓ (Pi.single j (word X w)) ≠ 0) :
        Hit X j (Function.update s (some b,i) r) ℓ := by
      refine .inr ⟨w,hh,fun k hk v hv => ?_⟩
      rw [atWord,unchanged _ _ _ _ hk]
      exact hm _ _ hv
    have ht := difference hne X (some b) s ℓ (word X w)
    have hw' : ℓ (Pi.single i (Frames.coeff X (some b) * word X w)) ≠ 0 := by
      simpa [atWord,word,Frames.coeff] using hw
    by_contra! hn
    rw [not_ne_iff.mp (mt (he true) hn.1),not_ne_iff.mp (mt (he false) hn.2),zero_add] at ht
    exact four_ne hw' hp ht.symm

def score (X : Bool → Mat N (ZMod p)) (ℓ : Freq I N p) :=
  ∑ j : I, 𝔼 s, flag (Hit X j s ℓ)

theorem score_lower (hc : Fintype.card I = 5) (hp : 4 < p)
    (hg : Generates X) (hl : ℓ ≠ 0) (hs : Safe ℓ) : 2 ≤ score X ℓ := by
  obtain ⟨i,a,ha⟩ := leader hg hl
  have he : (∑ _j ∈ univ.erase i, (1:ℝ)/2) = 2 := by
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,hc]
    norm_num
  rw [← he]
  refine le_trans (b := ∑ j ∈ univ.erase i, 𝔼 s, flag (Hit X j s ℓ)) ?_ ?_
  · apply sum_le_sum
    intro j hj
    exact half (a,i) _ (win_pair hp ha hs (mem_erase.mp hj).1.symm)
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ =>
    expect_nonneg fun _ _ => positive _)

end
end Multiplicity.Expansion.Six

