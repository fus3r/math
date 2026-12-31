import Positioning.Multiplicity.Projection
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
Projected words in the free group (multiplicity.tex §8). A clean cut
separates the two sides. An occurrence at the cut cannot have the same
forward tail and first label index as any other occurrence in either path.
-/
namespace Multiplicity.Stack
open Finset FreeGroup
open scoped BigOperators
noncomputable section

variable {A B F : Type*} [DecidableEq A] (dir : B → A × Bool) {k : ℕ}

def tree : Projection B (FreeGroup A) where
  root := 1
  ht x := x.toWord.length
  move x b := x * mk [dir b]
  start := by simp
  unit x b := by
    obtain ⟨a,t⟩ := dir b
    rw [toWord_mul_mk_eq]
    split
    · rename_i h
      have hp : x.toWord ≠ [] := by intro he; simp [he] at h
      right; rw [List.length_dropLast]
      have := List.length_pos_iff.mpr hp
      omega
    · left; simp

def truncated (x : FreeGroup A) (a : A × Bool) : Prop :=
  (x * mk [a]).toWord.length < x.toWord.length

theorem reducing (x : FreeGroup A) {a : A × Bool} (h : truncated x a) :
    x.toWord.getLast? = some (a.1,!a.2) := by
  obtain ⟨a,t⟩ := a
  unfold truncated at h
  rw [toWord_mul_mk_eq] at h
  split at h
  · assumption
  · simp at h

theorem unique (x : FreeGroup A) {a b : A × Bool}
    (ha : truncated x a) (hb : truncated x b) : a = b := by
  have he := Option.some.inj ((reducing x ha).symm.trans (reducing x hb))
  simpa [Prod.ext_iff] using he

theorem rare [Fintype A] [Nonempty A] [Fintype F] [Nonempty F]
    {γ : ℝ} (h : 1 ≤ γ^24 * (2 * Fintype.card A)) :
    (tree (Prod.fst : (A × Bool) × F → _)).Rare γ := by
  intro x
  rw [Cayley.mean_prod]
  change (𝔼 a : A × Bool, 𝔼 _ : F, if (x * mk [a]).toWord.length < x.toWord.length then (1:ℝ) else 0) ≤ _
  simp only [Fintype.expect_const]
  rw [Fintype.expect_eq_sum_div_card,sum_boole,div_le_iff₀ (by positivity)]
  have he : #{a : A × Bool | (x * mk [a]).toWord.length < x.toWord.length} ≤ 1 :=
    card_le_one.mpr fun a ha b hb => unique x (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,mul_comm _ (2:ℝ)]
  exact le_trans (by exact_mod_cast he) h

def word (p : Path B k) := (tree dir).node 1 p
def atTail (p : Path B k) (i : Fin k) := if (dir (p i)).2 then i.val else i.val+1
def tail (p : Path B k) (i : Fin k) := word dir p (atTail dir p i)
def height (p : Path B k) := (tree dir).trace p

omit [DecidableEq A] in
theorem side (p : Path B k) (i : Fin k) :
    i.val ≤ atTail dir p i ∧ atTail dir p i ≤ i.val+1 := by
  unfold atTail; split <;> omega

theorem length_tail (p : Path B k) (i : Fin k) :
    (tail dir p i).toWord.length = (height dir p).H (atTail dir p i) := rfl

theorem level (p : Path B k) (i : Fin k) :
    (height dir p).lev i = min (tail dir p i).toWord.length
      (tail dir p i * of (dir (p i)).1).toWord.length := by
  have he : word dir p (i.val+1) = word dir p i * mk [dir (p i)] :=
    (tree dir).node_step _ _ i
  change min (word dir p i).toWord.length (word dir p (i.val+1)).toWord.length = _
  rw [he,tail,atTail]
  cases h : dir (p i) with
  | mk a s =>
    cases s
    · have h' : mk [(a,false)] = (of a)⁻¹ := by rw [of,inv_mk]; rfl
      simp only [Bool.false_eq_true,↓reduceIte,he,h,h',inv_mul_cancel_right,min_comm]
    · rfl

theorem single (p : Path B k) {L : ℕ} {i j : Fin k}
    (hi : i ∉ (height dir p).bad L)
    (ht : tail dir p i = tail dir p j) (ha : (dir (p i)).1 = (dir (p j)).1) : i = j := by
  have h := (height dir p).cut hi
  have he : (height dir p).lev i = (height dir p).lev j := by
    rw [level,level,ht,ha]
  rcases lt_trichotomy i.val j.val with h'|h'|h'
  · have h1 := h.2.2 _ h' j.isLt.le
    have h2 := h.2.2 (j.val+1) (by omega) j.isLt
    unfold Height.lev at *
    omega
  · exact Fin.ext h'
  · have h1 := h.2.1 _ h'.le
    have h2 := h.2.1 (j.val+1) h'
    have h3 := (height dir p).step j j.isLt
    unfold Height.lev at *
    omega

theorem separate (p : Path B k) {L : ℕ} {i j l : Fin k}
    (hi : i ∉ (height dir p).bad L) (hj : j < i) (hl : i < l) :
    tail dir p j ≠ tail dir p l := by
  have h := (height dir p).cut hi
  intro he
  have he' := congrArg (fun x : FreeGroup A => x.toWord.length) he

  rw [length_tail,length_tail] at he'
  have := side dir p j
  have := side dir p l
  have h1 := h.2.1 (atTail dir p j) (by omega)
  have h2 := h.2.2 (atTail dir p l) (by omega) (by omega)
  omega

theorem above (p : Path B k) {L : ℕ} {i j : Fin k}
    (hi : i ∉ (height dir p).bad L) (hj : i ≤ j) :
    L < (tail dir p j).toWord.length := by
  have h := (height dir p).cut hi
  rcases hj.eq_or_lt with rfl|h'
  · rw [level] at h
    exact h.1.trans_le (min_le_left _ _)
  · have := side dir p j
    rw [length_tail]
    exact h.1.trans (h.2.2 _ (by omega) (by omega))

end
end Multiplicity.Stack

