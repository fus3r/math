import Positioning.Adjacency.Least

/-! Turn a lower estimate on the mean-zero subspace into an
interval for the least eigenvalue of normalized adjacency. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

open Transfer
variable {s : I → G} {δ : ℝ}

theorem form_lower (hδ : 0 ≤ δ) (h : LowerBound (fun i x => x * s i) δ)
    (x : EuclideanSpace ℝ G) : -δ * ‖x‖^2 ≤ ⟪op s x,x⟫ := by
  let f := x.ofLp
  change -δ * ‖vec f‖^2 ≤ ⟪op s (vec f),vec f⟫
  rw [norm_sq,quadratic,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := h.all (fun i => (Equiv.mulRight (s i)).bijective) f
  refine le_trans ?_ he
  nlinarith [sq_nonneg (𝔼 y, f y)]

theorem interval (hd : Directions s)
    (hh : (∀ i, s i ≠ (s i)⁻¹) ∨ ∀ i, s i = (s i)⁻¹)
    (hδ : 0 ≤ δ) (h : LowerBound (fun i x => x * s i) δ) :
    ∃ a : ℝ, IsLeast (spectrum (Graph.graph s)) a ∧ a ∈ Set.Icc (-δ) 0 := by
  have ht := hh.elim (oriented hd) (involutions hd)
  obtain ⟨a,⟨x,hx,he⟩,ha⟩ := minimum (symmetric s)
  have hn : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  refine ⟨a,⟨(eigen ht a).mpr ⟨x,hn,he⟩,?_⟩,?_,nonpositive hd ha⟩
  · intro b hb
    obtain ⟨y,hy,hu⟩ := (eigen ht b).mp hb
    have hh := ha y
    rw [hu,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    exact le_of_mul_le_mul_right hh (sq_pos_of_pos (norm_pos_iff.mpr hy))
  have hh := form_lower hδ h x
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,mul_one] at hh
  exact hh

end
end Multiplicity.Adjacency

