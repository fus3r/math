import Positioning.Models.Tower

/-! The limiting projection identities and the closed summand of an
exact subgroup type. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

namespace Tower
variable {T : Tower} {A B D : T.Place} {x y : T.Point}

theorem Valid.sup (ha : T.Valid A) (hb : T.Valid B) : T.Valid (A ⊔ B) :=
  (ha.and hb).mono fun _ h => sup_le h.1 h.2

theorem pr_join (ha : T.Valid A) (hb : T.Valid B) (x : T.Point) :
    T.pr A (T.pr B x) = T.pr (A ⊔ B) x := by
  have he := ((Words.mixing_limit T.n T.d).1.comp T.grows).mul (represents x).norm
  rw [zero_mul] at he
  rw [(lift_pr A (lift_pr B (represents x))).eq (lift_pr _ (represents x))]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
  filter_upwards [ha,hb] with i hi hj
  exact (T.stage i).join hi hj _

theorem pr_left (ha : T.Valid A) (hb : T.Valid B) (h : T.Below A B) (x : T.Point) :
    T.pr A (T.pr B x) = T.pr B x := by
  rw [pr_join ha hb,pr_eq (T := T) (A := A ⊔ B) (B := B) (h.mono fun _ hi => sup_eq_right.mpr hi)]

theorem below_refl (A : T.Place) : T.Below A A := .of_forall fun _ => le_rfl

def exactAt (D : T.Place) : Submodule ℝ T.Point where
  carrier := {x | ∀ A : T.Place, T.Valid A → T.pr A x = if T.Below A D then x else 0}
  zero_mem' := by intro A _; simp
  add_mem' := by
    intro x y hx hy A ha
    rw [map_add,hx _ ha,hy _ ha]; split <;> simp
  smul_mem' := by
    intro c x hx A ha
    rw [map_smul,hx _ ha]; split <;> simp

theorem exact_closed (D : T.Place) : IsClosed (T.exactAt D : Set T.Point) := by
  change IsClosed {x | ∀ A : T.Place, T.Valid A → T.pr A x = if T.Below A D then x else 0}
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun A => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun _ => isClosed_eq (T.pr A).continuous ?_
  by_cases h : T.Below A D
  · simp only [ite_eq_left h]; exact continuous_id
  · simpa only [ite_eq_right h] using (continuous_const : Continuous (fun _ : T.Point => (0:T.Point)))

instance exact_complete (D : T.Place) : CompleteSpace (T.exactAt D) :=
  (exact_closed D).completeSpace_coe

theorem exact_iff :
    x ∈ T.exactAt D ↔ ∀ A : T.Place, T.Valid A → T.pr A x = if T.Below A D then x else 0 :=
  Iff.rfl

theorem exact_fix (hx : x ∈ T.exactAt D) (ha : T.Valid A) (h : T.Below A D) :
    T.pr A x = x := by rw [exact_iff.mp hx A ha,ite_eq_left h]

theorem exact_zero (hx : x ∈ T.exactAt D) (ha : T.Valid A) (h : ¬T.Below A D) :
    T.pr A x = 0 := by rw [exact_iff.mp hx A ha,ite_eq_right h]

theorem exact_invariant (hd : T.Valid D) (hx : x ∈ T.exactAt D)
    {a : T.GroupSeq} (ha : ∀ᶠ i in along, a i ∈ D i) : T.act a x = x := by
  simpa only [exact_fix hx hd (below_refl D)] using pr_holds ha x

theorem exact_inner (ha : T.Valid A) (hb : T.Valid B)
    (hx : x ∈ T.exactAt A) (hy : y ∈ T.exactAt B)
    (hne : ¬ ∀ᶠ i in along, A i = B i) : ⟪x,y⟫ = 0 := by
  by_cases h : T.Below A B
  · have hh : ¬T.Below B A :=
      fun h' => hne ((h.and h').mono fun _ hh => le_antisymm hh.1 hh.2)
    rw [← exact_fix hy hb (below_refl B),← pr_symm,exact_zero hx hb hh,inner_zero_left]
  · rw [← exact_fix hx ha (below_refl A),pr_symm,exact_zero hy ha h,inner_zero_right]

end Tower

end
end Multiplicity.Models


