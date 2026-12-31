import Positioning.Words.Run
import Positioning.Cayley.Cycles

/-!
Projecting a labelled walk to its private coordinate. The single
geometric input is a condition on two edges with the same label and
a privately trivial gap. This accommodates both orientations as well
as involutions.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

open Cayley
variable {G : Type*} [Group G] [DecidableEq I] {s : I → G} {i : I} {w : Word I}

structure Trail (m : ℕ) (D F : Type*) [Field F] (s : I → G) where
  view : G → Record m I D F
  ink : G → Letter I → D → F
  mark : ∀ g a, ink g a ≠ 0
  next : ∀ g a, view (g * value s a) = view g * letter m a.1 (ink g a)
  edge : ∀ (i : I) (b c : Bool) (g k : G), view (g * value s (i,b)) = view k →
    Apart (ink g (i,b)) (ink k (i,c)) ∨ ink g (i,b) = ink k (i,c) ∨
      (k = g * value s (i,b) ∧ value s (i,b) * value s (i,c) = 1)

namespace Trail
variable (T : Trail m D F s)

def travel (g : G) (w : Word I) := (T.view g)⁻¹ * T.view (g * eval s w)

@[simp] theorem travel_nil (g : G) : T.travel g [] = 1 := by simp [travel]

theorem travel_cons (g : G) (a : Letter I) (w : Word I) :
    T.travel g (a::w) = letter m a.1 (T.ink g a) * T.travel (g * value s a) w := by
  unfold travel
  rw [eval_cons,← mul_assoc,T.next,mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

theorem travel_append (g : G) (u v : Word I) :
    T.travel g (u++v) = T.travel g u * T.travel (g * eval s u) v := by
  simp only [travel,eval_append,mul_assoc,mul_inv_cancel_left]

theorem travel_avoid (g : G) (h : occurrences i w = 0) : On (· ≠ i) (T.travel g w) := by
  induction w generalizing g with
  | nil => rw [travel_nil]; exact On.one _
  | cons a w ih =>
    have ha : a.1 ≠ i := fun he => count_eq_zero.mp h (mem_map.mpr ⟨_,mem_cons_self,he⟩)
    rw [travel_cons]
    exact (On.letter_mem (P := (· ≠ i)) ha _).mul
      (ih _ (by simpa [occurrences,ha] using h))

theorem directions (hm : 0 < m) (T : Trail m D F s) : Directions s := by
  have he (a : Letter I) (g : G) : ∃ d : D,
      (T.travel g [a]).coeff [(a.1,d)] ≠ 0 := by
    obtain ⟨d,hd⟩ := Function.ne_iff.mp (T.mark g a)
    exact ⟨d,by rw [travel_cons,travel_nil,mul_one,letter_first hm,put_here]; exact hd⟩
  constructor
  · intro j hj
    obtain ⟨d,hd⟩ := he (j,true) 1
    exact hd (by simp [travel,value,hj,delta])
  · intro a b hab
    obtain ⟨d,hd⟩ := he a 1
    by_contra hn
    have hu := T.travel_avoid (i := a.1) (1*value s a) (w := [b])
      (by simp [occurrences,Ne.symm hn])
    have ht : T.travel 1 [a] * T.travel (1*value s a) [b] = 1 := by
      rw [← show eval s [a] = value s a by simp,← travel_append]
      simp [travel,hab]
    let x := T.travel 1 [a]
    let y := T.travel (1*value s a) [b]
    have hv : y.coeff [(a.1,d)] = 0 := by
      by_contra hu'; exact hu _ hu' _ mem_cons_self rfl
    have hh := congrArg (fun z : Record m I D F => z.coeff [(a.1,d)]) ht
    change (x*y).coeff [(a.1,d)] = 0 at hh
    rw [Record.mul_coeff _ _ (short hm),conv_cons,conv_nil,front_apply,hv,
      y.base,mul_one,mul_zero,zero_add] at hh
    exact hd hh

end Trail

end
end Multiplicity.Words

