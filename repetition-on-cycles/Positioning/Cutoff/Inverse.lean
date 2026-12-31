import Positioning.Cutoff.Split
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! A self-adjoint operator bounded below on a closed invariant
subspace has uniformly bounded preimages there. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B S : E →L[ℝ] E} {c : ℝ}

variable [CompleteSpace E] {M : Submodule ℝ E}

theorem onto (h : SymmetricOp S) (hc : 0 < c) (hs : ∀ x, c*‖x‖ ≤ ‖S x‖) :
    Function.Surjective S := by
  have hb : AntilipschitzWith ⟨c⁻¹,by positivity⟩ S :=
    S.antilipschitz_of_bound (fun x => (le_inv_mul_iff₀ hc).mpr (hs x))
  have hr : IsClosed (LinearMap.range S.toLinearMap : Set E) :=
    hb.isClosed_range S.uniformContinuous
  let _ : CompleteSpace (LinearMap.range S.toLinearMap) := hr.completeSpace_coe
  refine (LinearMap.range_eq_top (f := S.toLinearMap)).mp (Submodule.orthogonal_eq_bot_iff.mp ?_)
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have he := (Submodule.mem_orthogonal _ _).mp hy (S (S y)) ⟨S y,rfl⟩
  rw [h,inner_self_eq_zero] at he
  have hh := hs y
  rw [he,norm_zero] at hh
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hh hc)

theorem preimage (h : SymmetricOp S) (hc : 0 < c)
    (hm : IsClosed (M : Set E)) (hi : ∀ x ∈ M, S x ∈ M) (hs : ∀ x ∈ M, c*‖x‖ ≤ ‖S x‖)
    {x : E} (hx : x ∈ M) : ∃ y ∈ M, ‖y‖ ≤ c⁻¹ * ‖x‖ ∧ S y = x := by
  let _ : CompleteSpace M := hm.completeSpace_coe
  let P := S.restrict hi
  have he : SymmetricOp P := fun u v => h u v
  obtain ⟨y,hy⟩ := onto he hc (fun v => hs v v.property) ⟨x,hx⟩
  have hh : S y = x := congrArg Subtype.val hy
  exact ⟨y,y.property,(le_inv_mul_iff₀ hc).mpr ((hs _ y.property).trans_eq (congrArg norm hh)),hh⟩

theorem powers (h : SymmetricOp S) (hc : 0 < c)
    (hm : IsClosed (M : Set E)) (hi : ∀ x ∈ M, S x ∈ M) (hs : ∀ x ∈ M, c*‖x‖ ≤ ‖S x‖)
    {x : E} (hx : x ∈ M) (hn : ‖x‖ ≤ 1) (k : ℕ) :
    ∃ z ∈ M, ‖z‖ ≤ (c⁻¹)^k ∧ x = S^[k] z := by
  induction k with
  | zero => exact ⟨x,hx,by simpa using hn,rfl⟩
  | succ k ih =>
    obtain ⟨y,hy,hy',he⟩ := ih
    obtain ⟨z,hz,hz',hf⟩ := preimage h hc hm hi hs hy
    refine ⟨z,hz,?_,?_⟩
    · rw [pow_succ']
      exact hz'.trans (mul_le_mul_of_nonneg_left hy' (by positivity))
    · rw [Function.iterate_succ_apply,hf,← he]

end
end Multiplicity.Cutoff

