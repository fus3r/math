import Positioning.Cutoff.Inverse

/-! Extracting a vector with bounded preimages from a near eigenvector. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B S : E →L[ℝ] E} {c : ℝ}

variable [CompleteSpace E] {a : ℝ} {M : Submodule ℝ E}

omit [CompleteSpace E] in
theorem orthogonal_residual (h : SymmetricOp S) (hi : ∀ x ∈ M, S x ∈ M)
    {u v : E} (hu : u ∈ M) (hv : v ∈ Mᗮ) (a : ℝ) :
    ‖S v - a • v‖ ≤ ‖S (u+v) - a • (u+v)‖ := by
  have hu' : S u - a • u ∈ M := M.sub_mem (hi _ hu) (M.smul_mem _ hu)
  have hv' : S v ∈ Mᗮ := by
    refine (Submodule.mem_orthogonal M _).mpr fun x hx => ?_
    rw [← h]
    exact (Submodule.mem_orthogonal M _).mp hv _ (hi _ hx)
  have he := (Submodule.mem_orthogonal M _).mp (Mᗮ.sub_mem hv' (Mᗮ.smul_mem a hv)) _ hu'
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),map_add,smul_add,
    add_sub_add_comm,norm_add_sq_real,he,mul_zero,add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem high (h : SymmetricOp S) (hs : ∀ x, ‖S x‖ ≤ ‖x‖)
    (hc : 0 < c) (hu : c ≤ 1) (ha : 2*c ≤ |a|) {x : E} (hx : ‖x‖ ≤ 1) :
    ∃ u : E, ‖u‖ ≤ 1 ∧ (∀ k : ℕ, ∃ z, ‖z‖ ≤ (c⁻¹)^k ∧ u = S^[k] z) ∧
      ‖x-u‖ ≤ c⁻¹ * ‖S x - a • x‖ := by
  obtain ⟨M,hm,hi,hh,hl⟩ := split h hs hc.le hu
  let _ : CompleteSpace M := hm.completeSpace_coe
  let u := M.starProjection x
  have hm' : u ∈ M := M.starProjection_apply_mem _
  have hn : ‖u‖ ≤ 1 := (M.norm_starProjection_apply_le _).trans hx
  refine ⟨u,hn,fun k => ?_,?_⟩
  · obtain ⟨z,_,hz⟩ := powers h hc hm hi hh hm' hn k
    exact ⟨z,hz⟩
  · have hv : x-u ∈ Mᗮ := Submodule.sub_starProjection_mem_orthogonal _
    have he := orthogonal_residual h hi hm' hv a
    rw [add_sub_cancel] at he
    have hh' := norm_sub_norm_le (a • (x-u)) (S (x-u))
    rw [norm_smul,Real.norm_eq_abs,norm_sub_rev (a • (x-u))] at hh'
    rw [le_inv_mul_iff₀ hc]
    linarith only [he,hh',hl _ hv,mul_le_mul_of_nonneg_right ha (norm_nonneg (x-u))]

theorem walk {G B J : Type} [Group G] [Fintype B] [Fintype J] (π : Rep G E) (W : Walk G B J)
    (he : ∀ x, W.op π x = S x) (h : SymmetricOp S) (hs : ∀ x, ‖S x‖ ≤ ‖x‖)
    (hc : 0 < c) (hu : c ≤ 1) (ha : 2*c ≤ |a|) {x : E} (hx : ‖x‖ ≤ 1) :
    ∃ u : E, W.High π c⁻¹ u ∧ ‖x-u‖ ≤ c⁻¹ * ‖W.op π x - a • x‖ := by
  simp only [Walk.High,funext he]
  obtain ⟨u,h₁,h₂,h₃⟩ := high h hs hc hu ha hx
  exact ⟨u,⟨h₁,h₂⟩,h₃⟩

end
end Multiplicity.Cutoff

