import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Group

/-!
Generator words and simple cycles. We retain the label and the orientation
even when a generator is an involution. Simplicity is expressed by the
absence of a shorter nonempty contiguous identity subword.
-/
namespace Cayley
open List
variable {G I : Type*} [Group G]

abbrev Letter (I : Type*) := I × Bool
abbrev Word (I : Type*) := List (Letter I)

def value (s : I → G) (a : Letter I) : G := if a.2 then s a.1 else (s a.1)⁻¹
def eval (s : I → G) (w : Word I) : G := (w.map (value s)).prod

@[simp] theorem eval_nil (s : I → G) : eval s [] = 1 := rfl
@[simp] theorem eval_cons (s : I → G) (a : Letter I) (w : Word I) :
    eval s (a :: w) = value s a * eval s w := by simp [eval]
@[simp] theorem eval_append (s : I → G) (u v : Word I) :
    eval s (u ++ v) = eval s u * eval s v := by simp [eval]

def Cycle (s : I → G) (w : Word I) : Prop :=
  3 ≤ w.length ∧ eval s w = 1 ∧
  ∀ v : Word I, v <:+: w → v ≠ [] → eval s v = 1 → v = w

/-- Distinct labels have disjoint inverse pairs. A two-letter cancellation
can consequently only use a single label. -/
structure Directions (s : I → G) : Prop where
  nontrivial : ∀ i, s i ≠ 1
  separate : ∀ a b, value s a * value s b = 1 → a.1 = b.1

variable [DecidableEq I]

def occurrences (i : I) (w : Word I) := (w.map Prod.fst).count i

@[simp] theorem occurrences_append (i : I) (u v : Word I) :
    occurrences i (u ++ v) = occurrences i u + occurrences i v := by
  simp [occurrences]

@[simp] theorem occurrences_single (i : I) (b : Bool) :
    occurrences i [(i,b)] = 1 := by simp [occurrences]

theorem occurrences_le (i : I) {u v : Word I} (h : u <:+: v) :
    occurrences i u ≤ occurrences i v := by
  obtain ⟨a,b,rfl⟩ := h
  simp only [occurrences_append]
  omega

/-- The cycle condition is meaningful also on a union of cosets of the
generated subgroup. Generation is a separate assertion. -/
structure Minimal (r : ℕ) (s : I → G) : Prop extends Directions s where
  repeats : ∀ w, Cycle s w → ∀ i, 0 < occurrences i w → r < occurrences i w

variable {s : I → G} {r : ℕ} {i : I}

theorem Minimal.weaken (h : Minimal r s) {t : ℕ} (ht : t ≤ r) : Minimal t s :=
  ⟨h.toDirections, fun w hw i hi => ht.trans_lt (h.repeats w hw i hi)⟩

/-- Each return in the word uses the distinguished label and has at least
three edges. This property is preserved on taking an interval. -/
def Protected (s : I → G) (i : I) (w : Word I) : Prop :=
  ∀ v : Word I, v <:+: w → v ≠ [] → eval s v = 1 →
    3 ≤ v.length ∧ 0 < occurrences i v

theorem Minimal.no_return (h : Minimal r s) {w : Word I}
    (hn : w ≠ []) (hp : Protected s i w) (hc : occurrences i w ≤ r) :
    eval s w ≠ 1 := by
  classical
  intro hw
  have hex : ∃ n, ∃ v : Word I, v <:+: w ∧ v ≠ [] ∧ eval s v = 1 ∧ v.length = n :=
    ⟨_,w,infix_refl _,hn,hw,rfl⟩
  obtain ⟨v,hv,hne,he,hlen⟩ := Nat.find_spec hex
  obtain ⟨h3,hi⟩ := hp v hv hne he
  have cy : Cycle s v := by
    refine ⟨h3,he,?_⟩
    intro u hu hnu heu
    exact hu.eq_of_length (le_antisymm hu.length_le (hlen.le.trans
      (Nat.find_min' hex ⟨u,hu.trans hv,hnu,heu,rfl⟩)))
  exact (not_lt_of_ge ((occurrences_le i hv).trans hc)) (h.repeats v cy i hi)

/-- Subgroup accessible without using a given label. -/
def omitGen (s : I → G) (i : I) : Subgroup G :=
  Subgroup.closure (s '' {j | j ≠ i})

omit [DecidableEq I] in
theorem mem_omitGen {j : I} (hj : j ≠ i) : s j ∈ omitGen s i :=
  Subgroup.subset_closure ⟨j,hj,rfl⟩

theorem word_avoiding {x : G} (hx : x ∈ omitGen s i) :
    ∃ w : Word I, eval s w = x ∧ occurrences i w = 0 := by
  induction hx using Subgroup.closure_induction_left with
  | one => exact ⟨[],rfl,rfl⟩
  | mul_left z hz y _ ih =>
    obtain ⟨j,hj,rfl⟩ := hz
    obtain ⟨w,hw,hc⟩ := ih
    change j ≠ i at hj
    exact ⟨(j,true) :: w, by simp [hw,value], by simpa [occurrences,hj] using hc⟩
  | inv_mul_cancel z hz y _ ih =>
    obtain ⟨j,hj,rfl⟩ := hz
    obtain ⟨w,hw,hc⟩ := ih
    change j ≠ i at hj
    exact ⟨(j,false) :: w, by simp [hw,value], by simpa [occurrences,hj] using hc⟩

theorem shortest_gap {x : G} (hx : x ∈ omitGen s i) (hne : x ≠ 1) :
    ∃ w : Word I, w ≠ [] ∧ eval s w = x ∧ occurrences i w = 0 ∧ Protected s i w := by
  classical
  obtain ⟨u,hu,hu'⟩ := word_avoiding hx
  have hex : ∃ n, ∃ w : Word I, eval s w = x ∧ occurrences i w = 0 ∧ w.length = n :=
    ⟨_,u,hu,hu',rfl⟩
  obtain ⟨w,hw,hc,hlen⟩ := Nat.find_spec hex
  refine ⟨w,fun e => hne (hw.symm.trans (by simp [e])),hw,hc,?_⟩
  rintro v ⟨a,b,rfl⟩ hv he
  have hh : eval s (a ++ b) = x := by simpa [he] using hw
  simp only [occurrences_append] at hc
  have hl := Nat.find_min' hex ⟨a ++ b,hh,by rw [occurrences_append]; omega,rfl⟩
  simp only [length_append] at hl hlen
  have := List.length_pos_iff.mpr hv
  omega

end Cayley
