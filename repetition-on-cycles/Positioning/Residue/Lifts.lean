import Positioning.Residue.Region

/-! Every vector in the exact unit ball has a lift to the finite
invariant unit balls. Pointwise truncation of the norms does not
change its class. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


section
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f : ∀ i, E i} {x : Space E}

def clip (f : ∀ i, E i) (i : ℕ) := (max 1 ‖f i‖)⁻¹ • f i

theorem clip_bound (f : ∀ i, E i) (i : ℕ) : ‖clip f i‖ ≤ 1 := by
  rw [clip,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),
    mul_one]
  exact le_max_right _ _

theorem clip_lift (hx : ‖x‖ ≤ 1) (h : Lift f x) : Lift (clip f) x := by
  have hh : Bdd (clip f) := ⟨1,.of_forall (clip_bound f)⟩
  have he : Tendsto (fun i => (max 1 ‖f i‖)⁻¹ - 1) along (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := (1:ℝ))).max h.norm
    rw [max_eq_left hx] at hu
    simpa using (hu.inv₀ one_ne_zero).sub_const 1
  refine ⟨hh,((Lift.mk _ _).eq h).mpr ?_⟩
  have hu := he.norm.mul h.norm
  rw [norm_zero,zero_mul] at hu
  exact hu.congr' (.of_forall fun i => by rw [← norm_smul,sub_smul,one_smul]; rfl)
end

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)

def represents (f : ∀ i, R.F i) (x : R.X) : Prop :=
  Lift (fun i => (f i : T.E i)) (x:T.Point)

theorem unit (x : R.X) (hx : ‖x‖ ≤ 1) :
    ∃ f, R.represents f x ∧ ∀ i, ‖f i‖ ≤ 1 := by
  let g i := project (T.π i) (R.D i) (Ultra.rep (x:T.Point) i)
  have hg (i : ℕ) : g i ∈ R.F i := fun _ h => proj_invariant _ _ _ h
  have hv : Lift g (x:T.Point) := by
    have hu := lift_pr R.D (Ultra.represents (x:T.Point))
    rwa [exact_fix x.property R.ok (below_refl R.D)] at hu
  refine ⟨fun i => ⟨clip g i,(R.F i).smul_mem _ (hg i)⟩,clip_lift hx hv,clip_bound _⟩

def bridge : Bridge R.finiteRep R.rep where
  rel := R.represents
  congr h he := Lift.congr h (he.mono fun _ e => congrArg Subtype.val e)
  norm {f x} h := Lift.norm (E := T.E) (f := fun i => (f i : T.E i)) (x := (x:T.Point)) h
  unit := R.unit
  zero := Lift.zero (E := T.E)
  add h h' := Lift.add (E := T.E) h h'
  smul c h := Lift.smul (E := T.E) h c
  act := by
    intro f x a h
    change Lift (fun i => (R.finiteRep i (a i) (f i) : T.E i)) (R.rep (push a) x : T.Point)
    rw [R.act_raw]
    simp only [finiteRep,rep_raw]
    exact lift_act _ h

end Region

end
end Multiplicity.Residue

