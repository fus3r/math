import Positioning.Expansion.Phase
import Positioning.Frames.Pattern

/-! Detect a nonzero column frequency by a shortest matrix word.
When a coordinate already detects the identity, choose one of
maximal chord distance instead. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

abbrev Column (I N : Type) (p : ℕ) := I → Mat N (ZMod p)
abbrev Freq (I N : Type) (p : ℕ) [Fact p.Prime] := Dual (ZMod p) (Column I N p)

def word (X : Bool → Mat N (ZMod p)) (w : List Bool) := (w.map X).prod

def Generates (X : Bool → Mat N (ZMod p)) :=
  ∀ d : Dual (ZMod p) (Mat N (ZMod p)), (∀ w, d (word X w) = 0) → d = 0

def atWord (X : Bool → Mat N (ZMod p)) (ℓ : Freq I N p) (i : I) (w : List Bool) :=
  ℓ (Pi.single i (word X w))

def phase (ℓ : Freq I N p) (i : I) := gap (ℓ (Pi.single i 1))

variable {X : Bool → Mat N (ZMod p)} {ℓ : Freq I N p}

theorem detects (hg : Generates X) (hl : ℓ ≠ 0) : ∃ i w, atWord X ℓ i w ≠ 0 := by
  by_contra! h
  have he (i : I) : ℓ.comp (LinearMap.single (ZMod p) (fun _ => Mat N (ZMod p)) i) = 0 :=
    hg _ (h i)
  apply hl
  apply LinearMap.ext
  intro v
  have hh : ∑ i, Pi.single i (v i) = v := by
    funext j
    rw [Finset.sum_apply,sum_pi_single,ite_eq_left (mem_univ j)]
  rw [← hh,map_sum]
  exact sum_eq_zero fun i _ => DFunLike.congr_fun (he i) (v i)

def Leads (X : Bool → Mat N (ZMod p)) (ℓ : Freq I N p) (i : I) (a : Option Bool) :=
  (a = none ∧ 0 < phase ℓ i ∧ ∀ j, phase ℓ j ≤ phase ℓ i) ∨
    ∃ b w, a = some b ∧ atWord X ℓ i (b::w) ≠ 0 ∧
      ∀ j v, v.length ≤ w.length → atWord X ℓ j v = 0

theorem leader (hg : Generates X) (hl : ℓ ≠ 0) : ∃ i a, Leads X ℓ i a := by
  obtain ⟨i,w,hw⟩ := detects hg hl
  have hn : ∃ n : ℕ, ∃ i w, atWord X ℓ i w ≠ 0 ∧ w.length = n := ⟨_,i,w,hw,rfl⟩
  obtain ⟨j,v,hv,he⟩ := Nat.find_spec hn
  cases v with
  | nil =>
    obtain ⟨c,_,hc⟩ := exists_max_image univ (phase ℓ) ⟨i,mem_univ i⟩
    exact ⟨c,none,.inl ⟨rfl,(gap_pos hv).trans_le (hc j (mem_univ _)),fun k => hc k (mem_univ _)⟩⟩
  | cons b v =>
    refine ⟨j,some b,.inr ⟨b,v,rfl,hv,?_⟩⟩
    intro k s hs
    by_contra hk
    exact Nat.find_min hn (m := s.length) (by simp at he; omega) ⟨k,s,hk,rfl⟩

end
end Multiplicity.Expansion

