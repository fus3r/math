import Positioning.Words.Turn

/-!
The cycle lemma of multiplicity.tex. The proof does not need to rotate
the walk. A possible initial gap is handled by the same forced cut as
any other gap.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

open Cayley
variable {G : Type*} [Group G] [DecidableEq I] {s : I → G} {i : I} {w : Word I}

namespace Trail
variable (T : Trail m D F s) (hf : CharOK F m) (hm : 2 ≤ m)
include hf hm

theorem leading (g : G) (b : Bool) (hp : Protected s i ((i,b)::w))
    (hn : 2*(occurrences i w + 1) ≤ m) :
    Run i (occurrences i w + 1) (T.ink g (i,b)) (T.travel g ((i,b)::w)) := by
  induction n : occurrences i w generalizing w g b with
  | zero =>
    rw [travel_cons]
    apply Run.start (T.mark g (i,b))
    by_cases he : T.travel (g * value s (i,b)) w = 1
    · rw [he]; exact Seen.one _ _
    · have h := (Seen.one (F := F) (D := D) (m := m) i (· = i)).gap
        (by omega) (T.travel_avoid (g * value s (i,b)) n) he
      simpa only [mul_one] using h
  | succ k ih =>
    obtain ⟨u,c,v,rfl,hu⟩ := first (show 0 < occurrences i w by omega)
    rw [occurrences_append,hu,zero_add,occurrence_cons] at n hn
    have hv := protected_infix hp ((suffix_append u ((i,c)::v)).isInfix.trans
      (suffix_cons _ _).isInfix)
    have h := ih (g * value s (i,b) * eval s u) c hv (by omega) (by omega)
    rw [travel_cons,travel_append]
    by_cases he : T.travel (g * value s (i,b)) u = 1
    · rw [he,one_mul]
      exact h.prepend (by omega) hf (T.mark _ _) (T.turn hp hu g he)
    · exact Run.start (T.mark _ _) ((h.show_term (by omega) hf hm).gap (by omega)
        (T.travel_avoid _ hu) he)

theorem detects (g : G) (hp : Protected s i w)
    (hi : 0 < occurrences i w) (hn : 2 * occurrences i w ≤ m) : T.travel g w ≠ 1 := by
  obtain ⟨u,b,v,rfl,hu⟩ := first hi
  rw [occurrences_append,hu,zero_add,occurrence_cons] at hn
  have ha := T.leading hf hm (g * eval s u) b
    (protected_infix hp (suffix_append _ _).isInfix) hn
  have hb := ha.show_term hn hf hm
  rw [travel_append]
  by_cases he : T.travel g u = 1
  · rw [he,one_mul]; exact hb.ne (by omega)
  exact (hb.gap hn (T.travel_avoid _ hu) he).ne (by omega)

theorem minimal (T : Trail m D F s) {M : ℕ} (hM : 2*M ≤ m) : Minimal M s := by
  refine ⟨T.directions (by omega),?_⟩
  intro u hc j hj
  by_contra! h
  have hp : Protected s j u := by
    intro v hv hn he
    rw [hc.2.2 _ hv hn he]
    exact ⟨hc.1,hj⟩
  apply T.detects hf hm 1 hp hj (by omega)
  simp [travel,hc.2.1]

end Trail

end
end Multiplicity.Words

