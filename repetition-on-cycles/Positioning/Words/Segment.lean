import Positioning.Words.Support

/-!
Forcing the segmentation of a word. We retain a little more information
than a nonzero coefficient: arbitrary prefixes whose last symbol has
the opposite kind produce zero. This encodes the loss of a run.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

theorem forced (f g : Raw A F) (u v : List A)
    (h : ∀ a b, a ++ b = u ++ v → f a ≠ 0 → g b ≠ 0 → a = u) :
    conv f g (u++v) = f u * g v := by
  rw [conv_sum,Finset.sum_eq_single u.length,take_left,drop_left]
  · intro j hj hn
    by_contra ht
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ht
    have hu := congrArg List.length (h _ _ (take_append_drop j _) ha hb)
    rw [length_take_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] at hu
    exact hn hu
  · intro hn; exact (hn (by simp)).elim

variable {P Q : I → Prop} {x y : Record m I D F} {u v : Text I D}

/-- The empty initial witness is permitted, so an absent end gap
does not require a separate version of the induction. -/
structure Mark (P : I → Prop) (x : Record m I D F) (w : Text I D) : Prop where
  good : x.coeff w ≠ 0
  first : ∀ a t, w = a::t → P a.1
  kill : ∀ t a, ¬P a.1 → x.coeff (t ++ a::w) = 0

theorem Mark.one (P : I → Prop) : Mark P (1 : Record m I D F) [] := by
  refine ⟨one_ne_zero,by simp,?_⟩
  intro t a _
  cases t <;> rfl

theorem Mark.nontrivial (h : Mark P x u) (hu : u ≠ []) : x ≠ 1 := by
  intro he
  subst x
  cases u with
  | nil => contradiction
  | cons => exact h.good rfl

theorem Mark.away (h : Mark Q y v) (ho : ∀ i, P i → ¬Q i) (t : Text I D)
    (hu : u ≠ []) (hs : ∀ a ∈ u, P a.1) : y.coeff (t ++ u ++ v) = 0 := by
  induction u using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u a _ =>
    rw [← append_assoc,append_assoc (t++u),singleton_append]
    exact h.kill _ _ (ho _ (hs _ (mem_append_right _ mem_cons_self)))

theorem Mark.step (hy : Mark Q y v) (ho : ∀ i, P i ↔ ¬Q i) (hx : On P x)
    (hne : u ≠ []) (hu : x.coeff u ≠ 0) (hw : Allowed m (u++v)) :
    Mark P (x*y) (u++v) := by
  have hh : ∀ a ∈ u, P a.1 := hx _ hu
  have hq : ∀ i, P i → ¬ Q i := fun i => (ho i).mp
  constructor
  · rw [Record.mul_coeff _ _ hw,forced _ _ u v]
    · exact mul_ne_zero hu hy.good
    intro a b he ha hb
    rcases append_eq_append_iff.mp he with ⟨z,hz,rfl⟩ | ⟨z,rfl,hz⟩
    · by_cases hn : z = []
      · simpa [hn] using hz.symm
      exact (hb (hy.away hq [] hn fun d hd => hh _ (hz ▸ mem_append_right _ hd))).elim
    · cases z with
      | nil => simp
      | cons d z =>
        exact (hq _ (hx _ ha _ (mem_append_right _ mem_cons_self)) (hy.first _ _ hz)).elim
  · intro a t he
    cases u with
    | nil => contradiction
    | cons b u =>
      rw [cons_append,cons.injEq] at he
      exact he.1 ▸ hh b mem_cons_self
  · intro t a ha
    by_contra hn
    have he : Allowed m (t ++ a::(u++v)) := by by_contra hw; exact hn (Record.zero _ _ hw)
    rw [Record.mul_coeff _ _ he] at hn
    obtain ⟨r,s,hrs,hr,hs⟩ := conv_nonzero hn
    rcases append_eq_append_iff.mp hrs with ⟨z,_,rfl⟩ | ⟨z,rfl,hz⟩
    · apply hs
      simpa only [append_assoc,cons_append,nil_append] using
        hy.away hq (z++[a]) hne hh
    · cases z with
      | nil =>
        rw [nil_append] at hz
        subst s
        apply hs
        simpa using hy.away hq [a] hne hh
      | cons d z =>
        rw [cons_append,cons.injEq] at hz
        exact ha (hz.1.symm ▸ hx _ hr _ (mem_append_right _ mem_cons_self))

end
end Multiplicity.Words

