import Positioning.Script.Rotations

/-! Single-occurrence specialization of a collision on two paths.
The shared catalogue simultaneously rotates all preceding tests. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

namespace Data
variable {W : Walk G (Base A M) J} {D : Directions A B M}
    {C : Core W.joint} {Y : L → G} {s : Idx A M J → Set G}
    (P : Data D C Y s)

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L]

omit [Fintype A] [Fintype M] in
theorem location_in (D : Directions A B M) (b : Path (Base A M) k) (t : Fin k) :
    D.location b t ∈ D.places b := mem_image_of_mem _ (mem_univ t)

variable [DecidableEq A]

theorem freedom {S : Finset (Op A B)} (h : P.Rule S) (f : Test (Base A M) J)
    (hs : D.support f ⊆ S) (hp : ∀ b : Path (Base A M) k, D.places b ⊆ S) :
    C.Freedom Prod.fst (D.radius f) (f.eval W Y) s k := by
  intro l _ b i j _ _ he t hn hl hu g r hg hr v hv
  let F := duo D f L b i j
  let w : Twin D f L k := .inr (false,t)
  let x (a : Twin D f L k) := P.entry (F.label a) (F.op a)
  let spin := motion D f L g r
  let y (a : Twin D f L k) :=
    if a = w then sign (b t).1.2 v else shiftBy C.K (spin a) (x a)
  have ho : ∀ a, F.op a ∈ S := by
    rintro (a|a)
    · exact hs a.2.property
    exact hp b (location_in D b a.2)
  have hm : P.Matches F spin y := by
    refine ⟨coherent D f L b i j g r hg hr,?_⟩
    intro a
    by_cases ha : a = w
    · subst a
      left
      refine ⟨alone D f L b i j t hn hl hu,?_⟩
      rw [show y w = sign (b t).1.2 v from ite_eq_left rfl]
      exact P.choice (b t,i t) v hv
    right
    exact ite_eq_right ha
  obtain ⟨R,hR,ht⟩ := h F ho spin y hm
  have hh (a) : Pair R (x a) (y a) := hR a
  have same (a) (ha : a ≠ w) : Pair R (x a) (shiftBy C.K (spin a) (x a)) := by
    simpa only [y,ite_eq_right ha] using hh a
  have hz : Pair R (f.eval W Y l) (moved g (f.eval W Y l)) :=
    P.rotate_test f l g fun a o ho => same (.inl (a,⟨o,ho⟩)) (by simp [w])
  refine Pair.agree ht (Pair.turn (Pair.path ?_) hz) (Pair.turn (Pair.path ?_) hz) he
  · intro a
    by_cases ha : a = t
    · subst a
      rw [Function.update_self,P.full]
      have ht' := hh w
      rw [show y w = sign (b t).1.2 v from ite_eq_left rfl] at ht'
      have hv' := ht'.oriented (b t).1.2
      rw [sign_sign] at hv'
      exact hv'
    rw [Function.update_of_ne ha]
    exact P.rotated b i r a (same (.inr (false,a)) (by simp [w,ha]))
  · intro a
    exact P.rotated b j r a (same (.inr (true,a)) (by simp [w]))

end Data

end
end Multiplicity.Script

