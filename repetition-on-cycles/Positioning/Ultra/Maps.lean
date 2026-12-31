import Positioning.Ultra.Inner

/-! Transfer rules for finite sums and contractive operators. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f g : ∀ i, E i}
variable {x y z : Space E}

variable {I : Type}

theorem Lift.sum (s : Finset I) {u : I → ∀ i, E i} {v : I → Space E}
    (h : ∀ t ∈ s, Lift (u t) (v t)) :
    Lift (fun i => ∑ t ∈ s, u t i) (∑ t ∈ s, v t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Lift.zero (E := E))
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun t ht => h t (mem_insert_of_mem ht))

theorem Lift.avg [Fintype I] {u : I → ∀ i, E i} {v : I → Space E}
    (h : ∀ t, Lift (u t) (v t)) :
    Lift (fun i => Multiplicity.avg fun t => u t i) (Multiplicity.avg v) :=
  (Lift.sum univ (fun t _ => h t)).smul _

theorem means [Fintype I] {u : I → ℕ → ℝ} {v : I → ℝ}
    (h : ∀ t, Tendsto (u t) along (𝓝 (v t))) :
    Tendsto (fun i => 𝔼 t, u t i) along (𝓝 (𝔼 t, v t)) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum univ (fun t _ => h t)).div_const _

structure Maps (T : ∀ i, E i → E i) : Prop where
  add : ∀ i x y, T i (x+y) = T i x + T i y
  smul : ∀ i (c : ℝ) x, T i (c • x) = c • T i x
  norm : ∀ i x, ‖T i x‖ ≤ ‖x‖

namespace Maps
variable {T : ∀ i, E i → E i} (H : Maps T)

include H in
theorem bdd (h : Bdd f) : Bdd (fun i => T i (f i)) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,hc.mono fun i hi => (H.norm i _).trans hi⟩

def val (x : Space E) : Space E := Ultra.mk _ (H.bdd (represents x).bdd)

theorem lift (h : Lift f x) : Lift (fun i => T i (f i)) (H.val x) := by
  refine ⟨H.bdd h.bdd,((Lift.mk _ _).eq (Lift.mk _ _)).mpr ?_⟩
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ ((h.eq (represents x)).mp rfl)
  refine .of_forall fun i => ?_
  have he := H.norm i (f i - rep x i)
  rw [sub_eq_add_neg,← neg_one_smul ℝ (rep x i),H.add,H.smul,neg_one_smul,← sub_eq_add_neg,neg_one_smul,← sub_eq_add_neg] at he
  exact he

theorem bound (x : Space E) : ‖H.val x‖ ≤ ‖x‖ :=
  le_of_tendsto_of_tendsto (H.lift (represents x)).norm (represents x).norm
    (.of_forall fun i => H.norm i _)

def lin : Space E →ₗ[ℝ] Space E where
  toFun := H.val
  map_add' x y := by
    refine (H.lift ((represents x).add (represents y))).unique ?_
    exact ((H.lift (represents x)).add (H.lift (represents y))).congr
      (.of_forall fun i => (H.add i _ _).symm)
  map_smul' c x := by
    refine (H.lift ((represents x).smul c)).unique ?_
    exact ((H.lift (represents x)).smul c).congr (.of_forall fun i => (H.smul i _ _).symm)

def op : Space E →L[ℝ] Space E := H.lin.mkContinuous 1 fun x => by
  rw [one_mul]; exact H.bound x

theorem apply (h : Lift f x) : Lift (fun i => T i (f i)) (H.op x) := H.lift h

end Maps

end
end Multiplicity.Ultra

