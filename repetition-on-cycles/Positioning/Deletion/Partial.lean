import Positioning.Deletion.Center

/-! A partially processed sample uses the identity projection on
processed indices. The zero branch also sets their weights to zero. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]
variable (π : Rep V E) (D : I → Subgroup V) (ρ : Rep G E) (s : I → G)
    {η : ℝ} (he : 0 ≤ η) (h : ∀ i, Commutes π (D i) ρ) (hc : ∀ i j, Near π (D i) (D j) η)


def partialSum (a : Finset I) (w : I → ℝ) (x : E) :=
  𝔼 i, w i * fluctuation π (if i ∈ a then D i else ⊥) ρ x (s i)

def drop (j : I) (w : I → ℝ) (i : I) := if i = j then 0 else w i

include he h hc in
theorem partial_split {a : Finset I} {j : I} (hj : j ∉ a)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : E) :
    |partialSum π D ρ s (insert j a) w x -
      (partialSum π D ρ s a w (project π (D j) x) +
        partialSum π D ρ s a (drop j w) (x - project π (D j) x))| ≤ 4*η*‖x‖^2 := by
  rw [partialSum,partialSum,partialSum,← expect_add_distrib,← expect_sub_distrib]
  apply expect_abs
  intro i
  by_cases hij : i = j
  · subst i
    simp only [mem_insert_self,ite_true,hj,ite_false,fluctuation_proj π _ ρ x (h j),
      fluctuation_bot,drop,zero_mul,add_zero,sub_self,abs_zero]
    positivity
  simp only [mem_insert,hij,false_or,drop,ite_false,← mul_add,← mul_sub,abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (hw i)).trans ?_
  refine fluctuation_split π _ ρ x _ (h j) ?_ _
  split
  · exact hc j i
  exact near_bot π _ he

omit [Nonempty I] [Fintype I] in
theorem dropped (j : I) {w : I → ℝ} (hw : ∀ i, |w i| ≤ 1) :
    ∀ i, |drop j w i| ≤ 1 := by
  intro i
  unfold drop
  split
  · simp
  exact hw _

end
end Multiplicity.Deletion

