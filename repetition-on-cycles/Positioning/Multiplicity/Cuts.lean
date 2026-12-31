import Positioning.Multiplicity.Tags

/-!
A clean cut is invisible to the equivalence classes of observations.
At the fully attached set, occurrences with the same forward edge
always carry the same parameter, and short tails use the old parameter.
-/
namespace Multiplicity.Stack
open Finset
noncomputable section

variable {A I : Type*} [DecidableEq A] (dir : I → A × Bool) {k : ℕ}
    {p q : Path I k} {D : Finset (Fin k)} {i j : Fin k} {N : ℕ}

theorem avoids {t : Fin k} (ht : t ∉ (height dir p).bad N)
    (h : sameEdge dir p i j) (hn : i ≠ j) (h1 : min i j ≤ t) (h2 : t ≤ max i j) : False := by
  rcases eq_or_ne i t with rfl|hi
  · exact hn (single dir p ht h.1 h.2)
  rcases eq_or_ne j t with rfl|hj
  · exact hn (single dir p ht h.1.symm h.2.symm).symm
  rcases lt_or_gt_of_ne hn with h'|h'
  · rw [min_eq_left h'.le] at h1
    rw [max_eq_right h'.le] at h2
    exact separate dir p ht (by omega : i < t) (by omega : t < j) h.1
  · rw [min_eq_right h'.le] at h1
    rw [max_eq_left h'.le] at h2
    exact separate dir p ht (by omega : j < t) (by omega : t < i) h.1.symm

theorem near_insert {t : Fin k} (ht : t ∉ (height dir p).bad N) :
    near dir N (insert t D) p i ↔ near dir N D p i := by
  refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨fun a ha => mem_insert_of_mem (h.1 a ha),h.2⟩⟩
  intro a ha
  exact (mem_insert.mp (h.1 a ha)).resolve_left fun he =>
    (above dir p ht (he ▸ ha : t ≤ i)).not_ge h.2

theorem linked_insert {t : Fin k} (ht : t ∉ (height dir p).bad N) :
    linked dir (insert t D) p i j ↔ linked dir D p i j := by
  constructor
  · rintro (h|⟨h,h'⟩)
    · exact Or.inl h
    by_cases hn : i = j
    · exact Or.inl hn
    right
    refine ⟨?_,h'⟩
    intro a ha hb
    rcases mem_insert.mp (h a ha hb) with rfl|hm
    · exact (avoids dir ht h' hn ha hb).elim
    · exact hm
  · rintro (h|⟨h,h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨fun a ha hb => mem_insert_of_mem (h a ha hb),h'⟩

theorem key_insert {t : Fin k} (ht : t ∉ (height dir p).bad N) (D : Finset (Fin k)) (i : Fin k) :
    key dir N (insert t D) p i = key dir N D p i := by
  classical
  have he : linked dir (insert t D) p i = linked dir D p i :=
    funext fun _ => propext (linked_insert dir ht)
  simp only [key, near_insert dir ht,he]

theorem key_full (N : ℕ) (h : sameEdge dir p i j) :
    key dir N univ p i = key dir N univ p j := by
  classical
  have hs (a b : Fin k) : linked dir univ p a b ↔ sameEdge dir p a b := by
    refine ⟨fun h' => ?_,fun h' => Or.inr ⟨fun t _ _ => mem_univ t,h'⟩⟩
    rcases h' with rfl|⟨_,h'⟩
    · exact ⟨rfl,rfl⟩
    · exact h'
  have he : linked dir univ p i = linked dir univ p j := by
    funext t
    apply propext
    rw [hs,hs,sameEdge,sameEdge,h.1,h.2]
  simp only [key,he,near,attached,mem_univ,implies_true, true_and,h.1]

theorem key_short (h : (tail dir p i).toWord.length ≤ N) : key dir N univ p i = none :=
  (key_none dir).mpr ⟨fun a _ => mem_univ a,h⟩

end
end Multiplicity.Stack

