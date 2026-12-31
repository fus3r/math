import Positioning.Words.Trail

/-! Locating the next occurrence and using simplicity at a potential reversal. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

open Cayley
variable {G : Type*} [Group G] [DecidableEq I] {s : I → G} {i : I} {w : Word I}

theorem occurrence_cons (b : Bool) (w : Word I) :
    occurrences i ((i,b)::w) = occurrences i w + 1 := by simp [occurrences]

theorem first (h : 0 < occurrences i w) :
    ∃ (u : Word I) (b : Bool) (v : Word I), w = u ++ (i,b)::v ∧ occurrences i u = 0 := by
  induction w with
  | nil => simp [occurrences] at h
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    by_cases hj : j = i
    · subst j; exact ⟨[],b,w,rfl,rfl⟩
    obtain ⟨u,c,v,rfl,hu⟩ := ih (by simpa [occurrences,hj] using h)
    exact ⟨(j,b)::u,c,v,rfl,by simpa [occurrences,hj] using hu⟩

theorem protected_infix {v : Word I} (h : Protected s i w) (hv : v <:+: w) :
    Protected s i v := fun _ h' => h _ (h'.trans hv)

namespace Trail
variable (T : Trail m D F s) {b c : Bool} {u v : Word I}

theorem no_reverse (hp : Protected s i ((i,b)::(u ++ (i,c)::v)))
    (hu : occurrences i u = 0) (g : G) :
    ¬ ((g * value s (i,b)) * eval s u = g * value s (i,b) ∧
        value s (i,b) * value s (i,c) = 1) := by
  rintro ⟨he,hc⟩
  have he' : eval s u = 1 := mul_left_cancel (he.trans (mul_one _).symm)
  by_cases hn : u = []
  · subst u
    have hh := hp [(i,b),(i,c)] ⟨[],v,rfl⟩ (by simp) (by simp [hc])
    exact (by simp at hh)
  · have hh := hp u ⟨[(i,b)],(i,c)::v,rfl⟩ hn he'
    exact (Nat.not_lt.mpr hu.le) hh.2

theorem turn (hp : Protected s i ((i,b)::(u ++ (i,c)::v)))
    (hu : occurrences i u = 0) (g : G)
    (ht : T.travel (g * value s (i,b)) u = 1) :
    Apart (T.ink g (i,b)) (T.ink (g * value s (i,b) * eval s u) (i,c)) ∨
      T.ink g (i,b) = T.ink (g * value s (i,b) * eval s u) (i,c) := by
  rcases T.edge i b c g _ (inv_mul_eq_one.mp ht) with h | h | h
  · exact .inl h
  · exact .inr h
  · exact (no_reverse hp hu g h).elim

end Trail

end
end Multiplicity.Words

