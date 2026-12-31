import Positioning.Multiplicity.Relative
import Positioning.Multiplicity.Stack

/-!
Grouping occurrences by projected edge and connected interval of
attached positions. The old input uses one extra class. These classes
are determined by the attached letters alone.
-/
namespace Multiplicity.Stack
open Finset
noncomputable section

variable {A I : Type*} [DecidableEq A] (dir : I → A × Bool) {k : ℕ}
    {p q : Path I k} {D : Finset (Fin k)} {i j : Fin k} {N : ℕ}

def symbols (p : Path I k) : Path (FreeGroup A) k := fun i => FreeGroup.mk [dir (p i)]

theorem word_eq (p : Path I k) (t : Fin k) :
    word dir p t = before (symbols dir p) t := by
  cases k with
  | zero => exact t.elim0
  | succ k =>
    induction t using Fin.induction with
    | zero => rw [before_zero]; rfl
    | succ i ih =>
      have he : word dir p (i.castSucc.val + 1) =
          word dir p i.castSucc * symbols dir p i.castSucc :=
        (tree dir).node_step _ _ i.castSucc
      rw [before_next, ← ih]; exact he

theorem tail_eq (p : Path I k) (i : Fin k) :
    tail dir p i = before (symbols dir p) i *
      (if (dir (p i)).2 then 1 else symbols dir p i) := by
  rw [← word_eq,tail,atTail]
  split
  · rw [mul_one]
  · exact (tree dir).node_step _ _ i

theorem relative_tail (hp : ∀ a ∈ D, p a = q a) (hi : i ∈ D) :
    tail dir p i =
      (before (symbols dir p) i * (before (symbols dir q) i)⁻¹) * tail dir q i := by
  rw [tail_eq, tail_eq dir q,← mul_assoc,inv_mul_cancel_right]
  simp [symbols,hp i hi]

def sameEdge (p : Path I k) (i j : Fin k) : Prop :=
  tail dir p i = tail dir p j ∧ (dir (p i)).1 = (dir (p j)).1

theorem sameEdge_local (hp : ∀ a ∈ D, p a = q a) (h : segment D i j) :
    sameEdge dir p i j ↔ sameEdge dir q i j := by
  unfold sameEdge
  have he := h.ratio (p := symbols dir p) (q := symbols dir q)
    (fun a ha => by simp [symbols,hp a ha])
  rw [relative_tail dir hp h.first, relative_tail dir hp h.symm.first,he,
    mul_right_inj,hp i h.first,hp j h.symm.first]

def near (N : ℕ) (D : Finset (Fin k)) (p : Path I k) (i : Fin k) : Prop :=
  attached D i ∧ (tail dir p i).toWord.length ≤ N

theorem near_local (hp : ∀ a ∈ D, p a = q a) :
    near dir N D p i ↔ near dir N D q i := by
  unfold near
  refine and_congr_right fun hi => ?_
  have he := hi.eq (p := symbols dir p) (q := symbols dir q) (fun a ha => by simp [symbols,hp a ha])
  rw [relative_tail dir hp (hi _ le_rfl),he,mul_inv_cancel,one_mul]

def linked (D : Finset (Fin k)) (p : Path I k) (i j : Fin k) : Prop :=
  i = j ∨ segment D i j ∧ sameEdge dir p i j

theorem linked_local (hp : ∀ a ∈ D, p a = q a) :
    linked dir D p i j ↔ linked dir D q i j :=
  or_congr_right (and_congr_right fun h => sameEdge_local dir hp h)

abbrev Key (k : ℕ) := Option (Finset (Fin k))

open scoped Classical in
def key (N : ℕ) (D : Finset (Fin k)) (p : Path I k) (t : Fin k) : Key k :=
  if near dir N D p t then none else some (univ.filter (linked dir D p t))

theorem key_local (hp : ∀ a ∈ D, p a = q a) (t : Fin k) :
    key dir N D p t = key dir N D q t := by
  classical
  have he : linked dir D p t = linked dir D q t :=
    funext fun _ => propext (linked_local dir hp)
  simp only [key, near_local dir hp, he]

theorem key_none : key dir N D p i = none ↔ near dir N D p i := by
  classical
  unfold key; split <;> simp_all

theorem key_segment (he : key dir N D p i = key dir N D p j) :
    i = j ∨ segment D i j := by
  classical
  by_cases hn : near dir N D p i
  · have hh := (key_none dir).mp (he.symm.trans ((key_none dir).mpr hn))
    right
    intro a _ ha
    rcases le_total i j with ht|ht
    · exact hh.1 a (ha.trans (max_eq_right ht).le)
    · exact hn.1 a (ha.trans (max_eq_left ht).le)
  have hn' : ¬ near dir N D p j := fun ht =>
    hn ((key_none dir).mp (he.trans ((key_none dir).mpr ht)))
  rw [key, key, ite_eq_right hn, ite_eq_right hn'] at he
  have ha : j ∈ univ.filter (linked dir D p i) := by
    rw [Option.some.inj he]
    exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
  exact (mem_filter.mp ha).2.imp_right And.left

end
end Multiplicity.Stack

