import Positioning.Expansion.Five
import Positioning.Expansion.Cost

/-! A merged shear on five entries uses at most sixty of the
listed generators. -/
namespace Multiplicity.Expansion.Six
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {B : Type} [Fintype B] [DecidableEq B] {c : B}
  (f : GroupSeminorm (CoreGroup (B × N) (ZMod p))) {d : ℝ} {X : Bool → Mat N (ZMod p)}

theorem sum_cost {A : Type} (j : Rows c) (r : A → Column (Rows c) N p) (hr : ∀ a, r a j = 0)
    (h : ∀ a, f (parallel j (r a) (hr a)) ≤ d) (T : Finset A) :
    f (parallel j (∑ a ∈ T, r a) (by simp [Finset.sum_apply,hr])) ≤ T.card * d := by
  have hs (T : Finset A) : (∑ a ∈ T, r a) j = 0 := by simp [Finset.sum_apply,hr]
  induction T using Finset.induction_on with
  | empty => simp [parallel_zero]
  | @insert a T ha ih =>
    simp only [sum_insert ha,parallel_add j _ _ (hr a) (hs T),card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one]
    exact (map_mul_le_add _ _ _).trans (by linarith [h a])

theorem merged_cost (j : Rows c) (s : Bits (Rows c)) (hd : 0 ≤ d)
    (hc : Fintype.card (Rows c) = 5)
    (h : ∀ {i k : B}, ∀ h : i ≠ k, ∀ a, f (Frames.shear h (Frames.coeff X a)) ≤ d) :
    f (parallel j (merged X j s) (merged_zero _ _ _)) ≤ 60*d := by
  let r (a : Option Bool × Rows c) : Column (Rows c) N p :=
    Pi.single a.2 (if a.2 ≠ j ∧ s a then (4:ℕ) • Frames.coeff X a.1 else 0)
  have hr (a) : r a j = 0 := by
    by_cases he : j = a.2
    · simp [r,he]
    simp [r,he]
  have he (a) : f (parallel j (r a) (hr a)) ≤ 4*d := by
    by_cases ha : a.2 ≠ j ∧ s a
    · have h' : a.2.val ≠ j.val := fun e => ha.1 (Subtype.ext e)
      simp only [show r a = Pi.single a.2 ((4:ℕ) • Frames.coeff X a.1) by simp [r,ha],
        parallel_single ha.1]
      exact (four_cost f _ _).trans (mul_le_mul_of_nonneg_left (h h' a.1) (by norm_num))
    simp [show r a = 0 by simp [r,ha],parallel_zero]
    positivity
  have hh : (∑ a, r a) = merged X j s := by
    funext k
    rw [Fintype.sum_prod_type,merged,Finset.sum_apply,Finset.sum_apply]
    apply sum_congr rfl
    intro b _
    simp [r,Finset.sum_apply,sum_pi_single,mask]
  have ht := sum_cost f j r hr he univ
  simp only [hh,card_univ,Fintype.card_prod,hc,Fintype.card_option,Fintype.card_bool] at ht
  push_cast at ht
  linarith

end
end Multiplicity.Expansion.Six

