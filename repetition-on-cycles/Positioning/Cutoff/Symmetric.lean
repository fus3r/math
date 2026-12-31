import Positioning.Cutoff.High
import Positioning.Multiplicity.Paths

/-! Spectral projection for signed, possibly partially deleted walks. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B S : E →L[ℝ] E} {c : ℝ}

variable {G B J : Type} [Group G] [Fintype B] [Fintype J] (π : Rep G E) (W : Walk G B J)

theorem joint (x : E) :
    W.op π x = avg (fun i => W.joint.amp i • π (W.joint.step i) x) :=
  by rw [avg_prod]; rfl

theorem channel (rev : Equiv.Perm (B × J)) (h : W.joint.Reversal rev) (x : E) :
    W.op π x = W.joint.op π x := by
  rw [joint,Channel.op]
  symm
  refine avg_equiv rev _ _ fun i => ?_
  rw [h.equal]
  by_cases he : W.joint.amp i = 0
  · rw [he,zero_smul,zero_smul]
  rw [h.inv _ he]

variable [Nonempty B] [Nonempty J]

theorem norm_walk (x : E) : ‖W.op π x‖ ≤ ‖x‖ := by
  rw [joint]
  refine (norm_avg _).trans (expect_bound fun i => ?_)
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (W.joint.bound _)

def linear : E →ₗ[ℝ] E where
  toFun := W.op π
  map_add' x y := by simp only [joint,map_add,smul_add,avg_add]
  map_smul' c x := W.op_smul π c x

def operator : E →L[ℝ] E := (linear π W).mkContinuous 1 (fun x => by
  rw [one_mul]; exact norm_walk _ _ _)

theorem symmetric (rev : Equiv.Perm (B × J)) (h : W.joint.Reversal rev) :
    SymmetricOp (operator π W) := by
  change SymmetricOp (W.op π)
  rw [funext (channel π W rev h)]
  exact W.joint.symmetric π rev h.inv h.equal

theorem project [CompleteSpace E] (rev : Equiv.Perm (B × J)) (h : W.joint.Reversal rev)
    {a : ℝ} (hc : 0 < c) (hu : c ≤ 1) (ha : 2*c ≤ |a|) {x : E} (hx : ‖x‖ ≤ 1) :
    ∃ u : E, W.High π c⁻¹ u ∧ ‖x-u‖ ≤ c⁻¹ * ‖W.op π x - a • x‖ :=
  walk π W (fun _ => rfl) (symmetric π W rev h) (norm_walk π W) hc hu ha hx

end
end Multiplicity.Cutoff

