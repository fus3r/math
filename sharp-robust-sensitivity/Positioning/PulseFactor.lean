import Positioning.PulsePack

namespace Pulse
open Strip Finset Classical
noncomputable section

variable {n : ℕ}

def factors (f : Word n → Bool) (x : Word n) (A : ℕ → Word n → Prop)
    (d h : ℕ) (p : PairPattern) (z : Labels n) : ℝ :=
  amp f (leftTest A x h z.1.card) x z.1 z.2.1 p.1 *
  amp f (rightTest A d) x z.1 z.2.2 p.2

theorem picked_eq (f : Word n → Bool) (x : Word n) (A : ℕ → Word n → Prop)
    (U : Finset (Fin n)) {d h : ℕ} (hd : d = 2 * U.card) (hh : h ≤ d) :
    (∑ w ∈ picked A x U d h, wt f x w) =
    ∑ p ∈ patterns d h, ∑ z ∈ parts U, factors f x A d h p z := by
  calc
    _ = ∑ j ∈ packs A x U d h, wt f x j.2.1 * wt f x j.2.2 := by
      refine sum_bij' (fun w _ => expandAt h w) (fun j _ => joinParts j)
        (fun _ hw => expand_mem hd hh hw) (fun _ hj => (join_mem hd hj).1)
        (fun _ _ => join_expand _ _) (fun _ hj => (join_mem hd hj).2) ?_
      intro w hw
      have he := endpt_walk x (mem_filter.mp hw).1
      have he' : endpt x (joinParts (expandAt h w)) = x := by rwa [join_expand]
      exact (congrArg (wt f x) (join_expand h w)).symm.trans (wt_split f he')
    _ = _ := by
      simp only [packs, sum_sigma, pairs, sum_product, factors, amp, sum_mul_sum]

theorem test_as_picked (f : Word n → Bool) (x : Word n) (A : ℕ → Word n → Prop)
    (U : Finset (Fin n)) (d : ℕ) :
    (∑ w ∈ walks U, if tests A x w then wt f x w else 0) =
    ∑ h ∈ range (d+1), ∑ w ∈ picked A x U d h, wt f x w := by
  simp only [picked, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  by_cases hw : tests A x w
  · simp only [hw, ite_true, true_and, earliest_sum]
  · simp [hw]

theorem rooted_factors (f : Word n → Bool) (x : Word n) {U : Finset (Fin n)}
    {d : ℕ} (hd : d = 2 * U.card) :
    rooted f U x =
      ∑ q ∈ range (d+1), ∑ h ∈ range (d+1), ∑ p ∈ patterns d h,
        ∑ z ∈ parts U, factors f x (maxTest (sens f) x d q) d h p z := by
  unfold rooted
  rw [← hd]
  refine sum_congr rfl ?_
  intro q _
  rw [test_as_picked _ _ _ _ d]
  exact sum_congr rfl (fun h hh => picked_eq f x _ U hd (Nat.le_of_lt_succ (mem_range.mp hh)))

end
end Pulse
