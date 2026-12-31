import Positioning.Residue.Walk
import Positioning.Cutoff.Symmetric

/-! The limiting slot mask and the high spectral vector on a single
normalizer quotient. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

def coeff (l : L) : ℝ := if W.Survives R.D l then 1 else 0

theorem mask : Mask (R.bundle W).tests (R.coeff W) := by
  constructor
  · intro l
    unfold coeff; split <;> simp
  · intro l h
    exact ite_eq_right (fun he => R.slot_ne W he h)

theorem check_sub [Fintype L] (x y : T.Point) :
    W.check R.D (x-y) = W.check R.D x - W.check R.D y := by
  rw [Sample.check,Sample.check,Sample.check,← avg_sub]
  apply avg_congr
  intro l
  unfold Sample.surviving
  split <;> simp

theorem slots_eq [Fintype L] (x : R.X) :
    (𝔼 l, R.coeff W l * ⟪x,R.rep ((R.bundle W).tests l) x⟫) = ⟪W.check R.D x,(x:T.Point)⟫ := by
  rw [Sample.check,avg_inner]
  apply expect_congr rfl
  intro l _
  rw [coeff,Sample.surviving,Submodule.coe_inner,real_inner_comm]
  split
  · rw [one_mul,R.slot_action W l _ ‹_›]
  · simp

variable [Fintype L] [Nonempty L] [Nonempty A] [Nonempty M] [Nonempty J]

def Large (δ : ℝ) : Prop :=
  ∃ (c : (R.trial W).slots → ℝ), Mask (R.trial W).old c ∧
  ∃ u, (R.trial W).walk.High (R.trial W).rep (δ/2)⁻¹ u ∧
    δ^2/32 < |𝔼 l, c l * ⟪u,(R.trial W).rep ((R.trial W).old l) u⟫|

theorem large {a δ : ℝ} (hd : 0 < δ) (ha : δ ≤ |a|) (ha' : |a| ≤ 1) (x : R.X)
    (hx : ‖x‖ = 1) (hr : ‖W.block R.D x - a • (x:T.Point)‖ ≤ (δ/2)*(δ^2/64))
    (hf : δ^2/16 < ⟪W.check R.D x,(x:T.Point)⟫) : R.Large W δ := by
  obtain ⟨u,hu,he⟩ := Cutoff.project R.rep (R.bundle W).joint (flip A M J) (R.trial_rev W)
    (by positivity : 0 < δ/2) (by linarith) (show 2*(δ/2) ≤ |a| by linarith) hx.le
  refine ⟨R.coeff W,R.mask W,u,hu,?_⟩
  have hh : ‖(x:T.Point) - u‖ ≤ δ^2/64 := by
    refine le_trans he ((inv_mul_le_iff₀ (by positivity : 0 < δ/2)).mpr ?_)
    rw [← Submodule.norm_coe,Submodule.coe_sub,R.walk_eq]
    exact hr
  have hy : ‖(x:T.Point)‖ + ‖(u:T.Point)‖ ≤ 2 := by
    rw [Submodule.norm_coe,Submodule.norm_coe,hx]
    linarith [hu.1]
  have hi := (quadratic_change (W.check_norm R.D) (R.check_sub W) (x:T.Point) (u:T.Point)).trans
    (mul_le_mul hy hh (norm_nonneg _) (by norm_num))
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  change δ^2/32 < 𝔼 l : L, R.coeff W l * ⟪u,R.rep ((R.bundle W).tests l) u⟫
  rw [R.slots_eq W u]
  linarith only [hf,(abs_sub_le_iff.mp hi).1]

end Region

end
end Multiplicity.Residue

