import Positioning.Cayley.Mean
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
Cuts in a projected walk, multiplicity.tex §8. We detach the inputs
outside a set of positions. On an ordinary path we can recover the
undisturbed count using only small sets. A finite difference cancels
as soon as it contains a position at which detachment changes nothing.
-/
namespace Multiplicity
open Finset
open scoped BigOperators
noncomputable section

variable {X : Type*}

def paritySign (A : Finset X) : ℝ := (-1)^#A

@[simp] theorem abs_paritySign (A : Finset X) : |paritySign A| = 1 := by
  simp [paritySign,abs_pow]

variable [DecidableEq X]

theorem parity_insert {x : X} {A : Finset X} (h : x ∉ A) :
    paritySign (insert x A) = -paritySign A := by
  simp [paritySign,card_insert_of_notMem h,pow_succ]

def diff (F : Finset X → ℝ) (D : Finset X) : ℝ :=
  ∑ A ∈ D.powerset, paritySign D * paritySign A * F A

theorem diff_insert (F : Finset X → ℝ) {x : X} {D : Finset X} (h : x ∉ D) :
    diff F (insert x D) = diff (fun A => F (insert x A)) D - diff F D := by
  unfold diff
  rw [sum_powerset_insert h, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun A hA => ?_
  rw [parity_insert h, parity_insert (show x ∉ A from fun hx => h (mem_powerset.mp hA hx))]
  ring

theorem sum_diff (F : Finset X → ℝ) (S : Finset X) :
    ∑ D ∈ S.powerset, diff F D = F S := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [diff,paritySign]
  | @insert x S hx ih =>
    rw [sum_powerset_insert hx, ← sum_add_distrib, ← ih (fun A => F (insert x A))]
    refine sum_congr rfl fun D hD => ?_
    rw [diff_insert F (show x ∉ D from fun h => hx (mem_powerset.mp hD h))]
    ring

theorem diff_zero (F : Finset X → ℝ) {x : X} {D : Finset X}
    (hx : x ∈ D) (h : ∀ A, F (insert x A) = F A) : diff F D = 0 := by
  rw [← insert_erase hx, diff_insert F (notMem_erase _ _),funext h,sub_self]

variable {k : ℕ}

def smallCuts (k : ℕ) := (univ : Finset (Finset (Fin k))).filter fun D => 4 * #D < k

def truncate (F : Finset (Fin k) → ℝ) : ℝ := ∑ D ∈ smallCuts k, diff F D

theorem truncate_eq (F : Finset (Fin k) → ℝ) {bad : Finset (Fin k)}
    (hb : 4 * #bad < k) (h : ∀ i ∉ bad, ∀ A, F (insert i A) = F A) :
    truncate F = F univ := by
  rw [truncate, ← sum_diff F univ]
  refine sum_subset (fun D _ => mem_powerset.mpr (subset_univ _)) ?_
  intro D _ hD
  have hn : ¬ D ⊆ bad := fun hs => hD (mem_filter.mpr
    ⟨mem_univ _,lt_of_le_of_lt (Nat.mul_le_mul_left 4 (card_le_card hs)) hb⟩)
  obtain ⟨i,hi,hb'⟩ := not_subset.mp hn
  exact diff_zero F hi (h _ hb')

theorem small_weight : (∑ D ∈ smallCuts k, (#D.powerset : ℝ)) ≤ 4^k := by
  have ht : #(smallCuts k) ≤ 2^k := by simpa using card_le_univ (smallCuts k)
  calc
    _ ≤ ∑ _ ∈ smallCuts k, (2:ℝ)^k := by
      refine sum_le_sum fun D _ => ?_
      rw [card_powerset]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show #D ≤ k by simpa using card_le_univ D))
    _ = (#(smallCuts k) : ℝ) * 2^k := by simp
    _ ≤ 2^k * 2^k := by gcongr; exact_mod_cast ht
    _ = _ := by rw [← mul_pow]; norm_num

theorem abs_truncate {F : Finset (Fin k) → ℝ} (h : ∀ A, |F A| ≤ 1) :
    |truncate F| ≤ 4^k := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans small_weight)
  intro D _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := D.powerset) (fun A _ => show
    |paritySign D * paritySign A * F A| ≤ 1 by simpa [abs_mul] using h A)

end
end Multiplicity

