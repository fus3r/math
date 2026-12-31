import Mathlib.Data.List.Infix
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.List.Count

/-!
The forbidden strings form a two-sided ideal. The bound is stated
for arbitrary finite sets of labels, so it also applies inside any
of the local algebras without dependence on the ambient alphabet.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {I D : Type*} {m : ℕ}

abbrev Text (I D : Type*) := List (I × D)

def Over (s : Finset I) (w : Text I D) : Prop := ∀ a ∈ w, a.1 ∈ s

def Allowed (m : ℕ) (w : Text I D) : Prop :=
  ∀ v, v <:+: w → ∀ s : Finset I, Over s v → v.length < (m+1)^s.card

variable {u v w : Text I D} {i : I}

theorem Allowed.infix (h : Allowed m w) (hv : v <:+: w) : Allowed m v :=
  fun _ hu => h _ (hu.trans hv)

theorem Allowed.bound (h : Allowed m w) (s : Finset I) (hs : Over s w) :
    w.length < (m+1)^s.card := h _ (infix_refl _) s hs

@[simp] theorem allowed_nil : Allowed m ([] : Text I D) := by
  intro v hv s _
  have := hv.length_le
  rw [length_nil] at this
  exact lt_of_le_of_lt this (Nat.pow_pos (by omega))

theorem short (h : w.length ≤ m) : Allowed m w := by
  intro v hv s hs
  by_cases hn : v = []
  · rw [hn,length_nil]; exact Nat.pow_pos (by omega)
  obtain ⟨a,ha⟩ := exists_mem_of_ne_nil _ hn
  have hc : 1 ≤ s.card := Finset.card_pos.mpr ⟨_,hs a ha⟩
  exact (Nat.lt_succ_of_le (hv.length_le.trans h)).trans_le
    (by simpa using Nat.pow_le_pow_right (by omega : m+1 > 0) hc)

def Avoid (i : I) (w : Text I D) : Prop := ∀ a ∈ w, a.1 ≠ i

def Gaps (m : ℕ) (i : I) (w : Text I D) : Prop :=
  ∀ v, v <:+: w → Avoid i v → Allowed m v

theorem Allowed.gaps (h : Allowed m w) (i : I) : Gaps m i w := fun _ hv _ => h.infix hv
theorem Gaps.infix (h : Gaps m i w) (hv : v <:+: w) : Gaps m i v :=
  fun _ hu => h _ (hu.trans hv)

def Pure (i : I) (w : Text I D) : Prop := ∀ a ∈ w, a.1 = i

theorem Pure.attach (h : Pure i u) (hv : Gaps m i v) : Gaps m i (u ++ v) := by
  intro w hw h'
  rcases infix_append_iff_ne_nil.mp hw with hu | ht | ⟨a,b,ha,_,rfl,hs,_⟩
  · by_cases he : w = []
    · rw [he]; apply allowed_nil
    obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ he
    exact (h' x hx (h x (hu.subset hx))).elim
  · exact hv _ ht h'
  · obtain ⟨x,hx⟩ := exists_mem_of_ne_nil _ ha
    exact (h' x (mem_append_left _ hx) (h x (hs.subset hx))).elim

theorem Gaps.attach (h : Allowed m u) (hv : Gaps m i v)
    (ht : ∀ a t, v = a::t → a.1 = i) : Gaps m i (u ++ v) := by
  intro w hw h'
  rcases infix_append_iff_ne_nil.mp hw with hu | hg | ⟨a,b,_,hb,rfl,_,hp⟩
  · exact h.infix hu
  · exact hv _ hg h'
  · cases b with
    | nil => contradiction
    | cons x b =>
      obtain ⟨t,he⟩ := hp
      exact (h' x (mem_append_right _ mem_cons_self) (ht x _ he.symm)).elim

variable [DecidableEq I]

def hits (i : I) (w : Text I D) : ℕ := countP (fun a => decide (a.1 = i)) w

@[simp] theorem hits_append (i : I) (u v : Text I D) : hits i (u++v) = hits i u + hits i v :=
  countP_append

theorem hits_zero : hits i w = 0 ↔ Avoid i w := by simp [hits,countP_eq_zero,Avoid]

theorem hits_pure (h : Pure i w) : hits i w = w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha := h a mem_cons_self
    have hh := ih (fun b hb => h b (mem_cons_of_mem _ hb))
    simpa [hits,countP_cons,ha] using congrArg Nat.succ hh

theorem hits_infix (h : v <:+: w) : hits i v ≤ hits i w := by
  obtain ⟨a,b,rfl⟩ := h
  simp only [hits_append]
  omega

end
end Multiplicity.Words

