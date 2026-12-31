import Positioning.Script.Exclude

/-! The two finite inequalities that suffice for production of a
violating trial. The observations need not have distinct labels. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J L K G E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
  [Group K] [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (κ : K →* G) (s : A × M → K) (u : Picks A M J L → G)
  (D : Picks A M J L → Subgroup G) (π : Rep G E)

def center (π : Rep G E) (D : Subgroup G) (x : E) := x - project π D x

def walk (x : E) := avg fun j : Idx A M J =>
  π (step κ s u j) (center π (D (.inl (pos j))) x)

def test (x : E) := avg fun l => center π (D (.inr (l,false)))
  (π ((u (.inr (l,false)))⁻¹ * u (.inr (l,true))) (center π (D (.inr (l,true))) x))

structure Success (δ t a : ℝ) (x : E) : Prop where
  lower : δ ≤ |a|
  upper : |a| ≤ 1
  unit : ‖x‖ = 1
  small : ‖walk κ s u D π x - a • x‖ ≤ t
  large : δ^2/2 ≤ ⟪test u D π x,x⟫

namespace Limit
variable {T : Tower} {ε : ℝ} (W : Sample T A M J L ε) {x : T.Point} {f : ∀ i, T.E i}

omit [Fintype L] in
theorem lift_walk (hx : Lift f x) :
    Lift (fun i => walk (T.κ i) (W.s i) (W.u i) (W.D i) (T.π i) (f i)) (W.walk x) :=
  Lift.avg fun j => lift_act (W.letter j) (W.lift_mask _ hx)

theorem lift_test (hx : Lift f x) :
    Lift (fun i => test (W.u i) (W.D i) (T.π i) (f i)) (W.slots x) :=
  Lift.avg fun l => W.lift_mask _ (lift_act (W.pair l) (W.lift_mask _ hx))

theorem lift_scale (hx : Lift f x) {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a along (𝓝 b)) :
    Lift (fun i => a i • f i) (b • x) := by
  have hh : Tendsto (fun i => ‖a i • f i‖) along (𝓝 (‖b‖ * ‖x‖)) := by
    simp only [norm_smul]
    exact ha.norm.mul hx.norm
  let h := bdd_of_limit hh
  refine ⟨h,((Lift.mk _ h).eq (hx.smul b)).mpr ?_⟩
  simp only [← sub_smul,norm_smul]
  simpa using (ha.sub_const b).norm.mul hx.norm

variable [Nonempty A] [Nonempty M] [Nonempty J] [Nonempty L]

theorem large {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t)
    (ht' : admissible δ ((δ/2)*(δ^2/64)) t) (he : error J ε ≤ t)
    (a : ℕ → ℝ) (f : ∀ i, T.E i)
    (h : ∀ i, Success (T.κ i) (W.s i) (W.u i) (W.D i) (T.π i) δ t (a i) (f i)) :
    ∃ R : Residue.Region T, R.Large W δ := by
  have ha := Ultra.converges (x := a) (C := 1) (.of_forall fun i => by
    rw [Real.norm_eq_abs]; exact (h i).upper)
  have hn : Tendsto (fun i => ‖f i‖) along (𝓝 1) :=
    tendsto_const_nhds.congr' (.of_forall fun i => (h i).unit.symm)
  have hx := Lift.mk f (bdd_of_limit hn)
  exact Residue.Region.select W hd ht ht' he
    (ge_of_tendsto ha.abs (.of_forall fun i => (h i).lower))
    (le_of_tendsto ha.abs (.of_forall fun i => (h i).upper))
    (tendsto_nhds_unique hx.norm hn)
    (le_of_tendsto ((lift_walk W hx).sub (lift_scale hx ha)).norm (.of_forall fun i => (h i).small))
    (ge_of_tendsto ((lift_test W hx).inner hx) (.of_forall fun i => (h i).large))

end Limit

end
end Multiplicity.Selection


