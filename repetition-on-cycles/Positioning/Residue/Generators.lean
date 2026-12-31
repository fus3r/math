import Positioning.Residue.Walk

/-! Generating inputs for the private factors of the finite walk.
The deleted letters have the singleton input set. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower} {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}

structure Inputs (W : Sample T A M J L ε) where
  set : ∀ i, Picks A M J L → Set (T.G i)
  one : ∀ i j, 1 ∈ set i j
  small : ∀ i j, set i j ⊆ W.D i j
  sample : ∀ i j, W.privateStep j i ∈ set i (.inl (pos j))
  stable : ∀ i j k, ∀ x ∈ set i j, transport (T.κ i k) x ∈ set i j

namespace Region
variable (R : Region T)
variable (W : Sample T A M J L ε) (P : Inputs W)

def generators (i : ℕ) (j : Idx A M J) : Set (R.Q i) :=
  {y | ∃ x : T.G i, ∃ hx : x ∈ P.set i (.inl (pos j)),
    reduce (R.take W i _ x (P.small i _ hx)) = y}

theorem generator_one (i : ℕ) (j : Idx A M J) : 1 ∈ R.generators W P i j := by
  refine ⟨1,P.one _ _,?_⟩
  apply reduce_one.mpr
  rw [take]; split <;> exact Subgroup.one_mem _

theorem generator_atom (i : ℕ) (j : Idx A M J) :
    reduce (R.mult W i j) ∈ R.generators W P i j :=
  ⟨W.privateStep j i,P.sample i j,rfl⟩

theorem generator_stable (i : ℕ) (j : Idx A M J) (g : R.Q i) (hg : g ∈ (R.core i).range)
    (x : R.Q i) (hx : x ∈ R.generators W P i j) :
    transport g x ∈ R.generators W P i j := by
  obtain ⟨k,rfl⟩ := hg
  obtain ⟨a,ha,rfl⟩ := hx
  by_cases hh : R.Active W i (.inl (pos j))
  · let d := coreIn (R.good i) (T.stage i).stable k
    refine ⟨_,P.stable i _ k a ha,?_⟩
    change reduce _ = (reduce d)⁻¹ * reduce _ * reduce d
    rw [← map_inv,← map_mul,← map_mul]
    apply congrArg reduce
    apply Subtype.ext
    rw [R.take_live W _ hh,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,R.take_live W _ hh]
    rfl
  · rw [R.take_dead W _ hh,map_one,transport,mul_one,inv_mul_cancel]
    exact R.generator_one W P i j

def finiteCore (i : ℕ) : Core (R.walkAt W i).joint where
  K := (R.core i).range
  shift j := R.equiv i (W.base j.1 i)
  H j := Subgroup.closure (R.generators W P i j)
  atom j := reduce (R.mult W i j)
  atom_mem j := Subgroup.subset_closure (R.generator_atom W P i j)
  factor _ := map_mul reduce _ _
  stable j := stable_inputs (R.generator_stable W P i j)

def fibres : Fibres (R.bundle W) where
  core := R.finiteCore W P
  gens := R.generators W P
  one := R.generator_one W P
  atom := R.generator_atom W P
  closure _ _ := rfl
  stable := R.generator_stable W P

theorem duplicate (i : ℕ) : ((R.fibres W P).core i).duplicates := fun _ _ _ => rfl

theorem reverse (i : ℕ) (j : Idx A M J) :
    (R.fibres W P).gens i (flip A M J j) = (R.fibres W P).gens i j := rfl

theorem mix (i : ℕ) [fin : Fintype ((R.fibres W P).core i).K] :
    Mixing ((R.fibres W P).core i).shift ε :=
  by
    let _ : Fintype (R.core i).range := fin
    exact change_group (R.equiv i) (W.mix i)

end Region

end
end Multiplicity.Residue

