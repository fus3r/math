import Positioning.Script.Law
import Positioning.Residue.Damping

/-! A sample carrying the ambient specialization law and its chart
in the finite normalizer quotient. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

open Residue Models.Tower
variable {T : Tower} {A B M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}

structure Rich (W : Sample T A M J L ε) (D : Directions A B M) (S : Finset (Op A B))
    extends Residue.Inputs W where
  inv : ∀ i j, ∀ x ∈ set i j, x⁻¹ ∈ set i j
  θ : ∀ i, Op A B →* T.K i
  token : ∀ i j, W.s i j = θ i (D.token j)
  law : ∀ i, Law (T.κ i) (θ i) (W.u i) (set i) S

namespace Rich
variable {W : Sample T A M J L ε} {D : Directions A B M} {S : Finset (Op A B)}
    (H : Rich W D S) (R : Region T) (i : ℕ)

def chart : Chart A B (Picks A M J L) (R.core i).range where
  θ := (R.core i).comp (H.θ i)
  v j := reduce (R.input W i j)
  opts j := {z | ∃ x : T.G i, ∃ hx : x ∈ H.set i j, reduce (R.take W i j x (H.small i j hx)) = z}

theorem shift (b : Base A M) : W.base b i = H.θ i (D.dir b) := by
  simp only [Sample.base,Models.shift,Directions.dir,sign,H.token,apply_ite (H.θ i),map_inv]

theorem inv_mem (j : Picks A M J L) (z : R.Q i) (hz : z ∈ (H.chart R i).opts j) :
    z⁻¹ ∈ (H.chart R i).opts j := by
  obtain ⟨x,hx,rfl⟩ := hz
  refine ⟨x⁻¹,H.inv i j x hx,?_⟩
  rw [← map_inv]
  apply congrArg reduce
  by_cases h : R.Active W i j
  · apply Subtype.ext
    rw [R.take_live W _ h,Subgroup.coe_inv,R.take_live W _ h]
  rw [R.take_dead W _ h,R.take_dead W _ h,inv_one]

theorem one_mem (j : Picks A M J L) : 1 ∈ (H.chart R i).opts j := by
  refine ⟨1,H.one _ _,?_⟩
  apply reduce_one.mpr
  rw [Region.take]
  split <;> exact Subgroup.one_mem _

def turn (o : Op A B) : R.N i :=
  coreIn (R.good i) (T.stage i).stable (H.θ i o)

def lift (j : Picks A M J L) (o : Op A B) : R.N i :=
  moved (H.turn R i o) (R.input W i j)

theorem reduce_lift (j : Picks A M J L) (o : Op A B) :
    reduce (H.lift R i j o) = (H.chart R i).entry j o := by
  rw [lift,moved,map_mul,map_mul,map_inv]
  rfl

theorem lift_live {j : Picks A M J L} (h : R.Active W i j) (o : Op A B) :
    (H.lift R i j o).val = moved (T.κ i (H.θ i o)) (W.u i j) := by
  rw [lift,moved,Subgroup.coe_mul,Subgroup.coe_mul,Region.input,R.take_live W _ h]
  rfl

theorem dead {j : Picks A M J L} (h : ¬R.Active W i j) (o : Op A B) :
    (H.chart R i).entry j o = 1 := by
  simp [Chart.entry,chart,Region.input,R.take_dead W _ h,moved]

end Rich

end
end Multiplicity.Script

