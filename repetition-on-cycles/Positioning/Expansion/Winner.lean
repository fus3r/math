import Positioning.Expansion.Shear

/-! Winning coordinates are mutually exclusive. Flipping one bit
of a randomized shear makes the prescribed coordinate win for
at least one of the two bit settings. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

def Win (X : Bool → Mat N (ZMod p)) (j : I) (ℓ : Freq I N p) : Prop :=
  (0 < phase ℓ j ∧ ∀ k, k ≠ j → phase ℓ k < phase ℓ j) ∨
  (∃ w, atWord X ℓ j w ≠ 0 ∧ ∀ k, k ≠ j → ∀ v, v.length ≤ w.length → atWord X ℓ k v = 0)

def Safe (ℓ : Freq I N p) := ∀ j, phase ℓ j ≤ 1/4

def Hit (X : Bool → Mat N (ZMod p)) (j : I) (a : Option Bool) (s : I → Bool)
    (ℓ : Freq I N p) := Win X j ((modify j (Frames.coeff X a) s).dualMap ℓ)

variable {X : Bool → Mat N (ZMod p)} {ℓ : Freq I N p} {i j : I} {a : Option Bool}

omit [Fintype I] in
theorem Win.nonzero (h : Win X j ℓ) : ℓ ≠ 0 := by
  rintro rfl
  simp [Win,phase,atWord] at h

omit [Fintype I] in
theorem Win.unique (h : Win X i ℓ) (h' : Win X j ℓ) : i = j := by
  by_contra hn
  rcases h with ⟨hi,hs⟩|⟨w,hw,hs⟩ <;> rcases h' with ⟨hj,ht⟩|⟨v,hv,ht⟩
  · exact (hs j (Ne.symm hn)).not_ge (ht i hn).le
  · have hh : ℓ (Pi.single i 1) = 0 := ht i hn [] (Nat.zero_le _)
    simp [phase,hh] at hi
  · have hh : ℓ (Pi.single j 1) = 0 := hs j (Ne.symm hn) [] (Nat.zero_le _)
    simp [phase,hh] at hj
  rcases le_total w.length v.length with hu|hu
  · exact hw (ht i hn w hu)
  exact hv (hs j (Ne.symm hn) v hu)

omit [Fintype I] in
theorem win_pair (hp : 4 < p) (h : Leads X ℓ i a) (hs : Safe ℓ) (hne : i ≠ j) (s : I → Bool) :
    Hit X j a (Function.update s i true) ℓ ∨ Hit X j a (Function.update s i false) ℓ := by
  rcases h with ⟨rfl,hi,hm⟩|⟨b,w,rfl,hw,hm⟩
  · have he (r : Bool)
        (hh : phase ℓ i < phase ((modify j (1 : Mat N (ZMod p)) (Function.update s i r)).dualMap ℓ) j) :
        Hit X j none (Function.update s i r) ℓ := by
      refine .inl ⟨hi.trans hh,fun k hk => ?_⟩
      change gap ((modify j 1 (Function.update s i r)).dualMap ℓ (Pi.single k 1)) < _
      rw [unchanged _ _ _ _ hk]
      exact (hm k).trans_lt hh
    by_contra! hn
    have hu := gap_triangle ((4:ℕ) • ℓ (Pi.single i 1))
      ((modify j 1 (Function.update s i false)).dualMap ℓ (Pi.single j 1))
    have ht := difference hne 1 s ℓ 1
    rw [one_mul] at ht
    rw [← ht] at hu
    exact (gap_four hi (hs i)).not_ge (hu.trans (by
      rw [two_mul]; exact add_le_add (le_of_not_gt (mt (he true) hn.1))
        (le_of_not_gt (mt (he false) hn.2))))
  · have he (r : Bool)
        (hh : (modify j (X b) (Function.update s i r)).dualMap ℓ (Pi.single j (word X w)) ≠ 0) :
        Hit X j (some b) (Function.update s i r) ℓ := by
      refine .inr ⟨w,hh,fun k hk v hv => ?_⟩
      rw [atWord,unchanged _ _ _ _ hk]
      exact hm _ _ hv
    have ht := difference hne (X b) s ℓ (word X w)
    have hw' : ℓ (Pi.single i (X b * word X w)) ≠ 0 := by simpa [atWord,word] using hw
    by_contra! hn
    rw [not_ne_iff.mp (mt (he true) hn.1),not_ne_iff.mp (mt (he false) hn.2),zero_add] at ht
    exact four_ne hw' hp ht.symm

end
end Multiplicity.Expansion

