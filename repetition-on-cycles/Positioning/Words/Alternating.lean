import Positioning.Words.Segment
import Positioning.Words.Interleave

/-!
Assembling all nonzero terms without loss at truncation. The budget n
counts occurrences in the original walk. Intervening gaps cost nothing.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

variable [DecidableEq I] {i : I} {x y : Record m I D F} {n k : ℕ} {P : I → Prop}

def Seen (i : I) (P : I → Prop) (n : ℕ) (x : Record m I D F) : Prop :=
  ∃ w, Mark P x w ∧ Gaps m i w ∧ hits i w ≤ 2*n ∧ (0 < n → w ≠ [])

theorem Seen.one (i : I) (P : I → Prop) : Seen i P 0 (1 : Record m I D F) :=
  ⟨[],Mark.one _,allowed_nil.gaps _,by simp [hits],by simp⟩

theorem Seen.ne (h : Seen i P n x) (hn : 0 < n) : x ≠ 1 := by
  obtain ⟨_,hw,_,_,hp⟩ := h
  exact hw.nontrivial (hp hn)

theorem Seen.gap (h : Seen i (· = i) n x) (hn : 2*n ≤ m)
    (hy : On (· ≠ i) y) (hne : y ≠ 1) : Seen i (· ≠ i) n (y*x) := by
  obtain ⟨v,hv,hg,hc,_⟩ := h
  obtain ⟨u,hu,hu',hu''⟩ := Record.witness hne
  have ha := Gaps.attach hu hg hv.first
  have hh : hits i (u++v) ≤ 2*n := by
    rw [hits_append,hits_zero.mpr (hy _ hu''),zero_add]; exact hc
  exact ⟨_,hv.step (fun _ => Iff.rfl) hy hu' hu'' (ha.allowed (hh.trans hn)),
    ha,hh,fun _ => by simp [hu']⟩

theorem Seen.head (h : Seen i (· ≠ i) k x) (hn : 2*n ≤ m)
    (hf : CharOK F m) (hm : 2 ≤ m)
    {X : D → F} {l : List (D → F)} (hx : X ≠ 0) (hc : (X::l).IsChain Apart)
    (hl : l.length+1+k ≤ n) : Seen i (· = i) n (line m i (X::l) * x) := by
  obtain ⟨v,hv,hg,hd,_⟩ := h
  obtain ⟨u,hu,hu',hu''⟩ := line_witness hf hm i hx hc (by omega)
  have he := line_pure (m := m) (i := i) (X::l)
  have hp : Pure i u := he _ hu''
  have ha := hp.attach hg
  have hh : hits i (u++v) ≤ 2*n := by rw [hits_append,hits_pure hp]; omega
  exact ⟨_,hv.step (fun a => by simp) he hu hu'' (ha.allowed (hh.trans hn)),
    ha,hh,fun _ => by simp [hu]⟩

end
end Multiplicity.Words

