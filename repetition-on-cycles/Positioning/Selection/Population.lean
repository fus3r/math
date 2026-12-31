import Positioning.Selection.Rich
import Positioning.Draw.Sample

/-! A population of positive labels, indexed by a core shift and an
unrestricted triple. Invalid inputs have zero operator. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {N : Type} [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]

abbrev K (N : Type) [Fintype N] [DecidableEq N] (p : ℕ) [Fact p.Prime] :=
  CoreGroup N (ZMod p)
abbrev V (N : Type) (p : ℕ) := Triple N (ZMod p)

structure Population (N : Type) [Fintype N] [DecidableEq N] (m p : ℕ) [Fact p.Prime] where
  T : Type
  [dec : DecidableEq T]
  [small : Finite T]
  [finite : Fintype (Total m T N p)]
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  π : Rep (Total m T N p) E
  label : K N p × V N p → T
  valid : V N p → Prop

attribute [instance] Population.dec Population.small Population.finite
  Population.normed Population.inner Population.fin

def turn (g : K N p) : V N p ≃ V N p where
  toFun := Frames.push g.val
  invFun := Frames.push (g⁻¹).val
  left_inv x := by rw [Frames.push_mul,← Matrix.SpecialLinearGroup.coe_mul,inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one,Frames.push_one]
  right_inv x := by rw [Frames.push_mul,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one,Frames.push_one]

namespace Population
variable (U : Population N m p)

def subgroup (i : U.T) := localPart m N p i

def positive (v : K N p × V N p) := gen m (U.label v) v.2 * root m U.T N p v.1

def part (x : U.E) (u : Bool) (v : K N p × V N p) :=
  U.π (sign u (U.positive v)) (center U.π (U.subgroup (U.label v)) x)

def F (x : U.E) (u : Bool) (v : K N p × V N p) :=
  if U.valid v.2 then U.part x u v else 0

def op (x : U.E) := Draw.mean (U.F x)

theorem normalizes (v : K N p × V N p) :
    U.positive v ∈ Subgroup.normalizer (U.subgroup (U.label v) : Set _) :=
  Subgroup.mul_mem _ (Subgroup.le_normalizer (gen_mem _ _))
    (Layers.normalizes (fun g _ h => Frames.rotate_local g h) _)

theorem part_symm (x y : U.E) (v : K N p × V N p) :
    ⟪U.part x true v,y⟫ = ⟪x,U.part y false v⟫ := by
  let D := U.subgroup (U.label v)
  let g := U.positive v
  change ⟪U.π g (center U.π D x),y⟫ = ⟪x,U.π g⁻¹ (center U.π D y)⟫
  rw [Multiplicity.shift,center,center,inner_sub_left,proj_symm,map_sub,inner_sub_right,
    proj_commute _ _ _ (Subgroup.inv_mem _ (U.normalizes v))]

theorem symm (x : U.E) (v : K N p × V N p) : ⟪U.F x false v,x⟫ = ⟪U.F x true v,x⟫ := by
  unfold F
  split
  · rw [U.part_symm,real_inner_comm]
  rfl

theorem bound (x : U.E) (u : Bool) (v : K N p × V N p) : ‖U.F x u v‖ ≤ ‖x‖ := by
  rw [F]
  split
  · rw [part,LinearIsometryEquiv.norm_map]
    exact proj_sub _ _ _
  rw [norm_zero]
  exact norm_nonneg _

end Population

end
end Multiplicity.Selection

