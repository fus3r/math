import Positioning.Adjacency.Operator
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A least eigenvalue is attained, bounds every Rayleigh quotient,
and is nonpositive on a loop-free graph by testing a vertex indicator. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem minimum [Nontrivial E] {T : E →ₗ[ℝ] E} (hs : T.IsSymmetric) :
    ∃ a : ℝ, (∃ x : E, ‖x‖ = 1 ∧ T x = a • x) ∧ ∀ y, a * ‖y‖^2 ≤ ⟪T y,y⟫ := by
  let e := hs.eigenvectorBasis rfl
  let a := hs.eigenvalues rfl
  have he (i) : T (e i) = a i • e i := hs.apply_eigenvectorBasis rfl i
  have : Nonempty (Fin (Module.finrank ℝ E)) := ⟨⟨0,Module.finrank_pos⟩⟩
  obtain ⟨i,_,hi⟩ := univ.exists_min_image a univ_nonempty
  refine ⟨a i,⟨e i,e.norm_eq_one i,he i⟩,fun y => ?_⟩
  rw [← real_inner_self_eq_norm_sq,← e.sum_inner_mul_inner y y,← e.sum_inner_mul_inner (T y) y,
    mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [hs,he,real_inner_smul_right,real_inner_comm (e j),mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right (hi _ (mem_univ _)) (sq_nonneg _)

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

open Transfer
variable {s : I → G} (hd : Directions s)
    (ht : ∀ x f, (𝔼 a : Letter I, f (x * Cayley.value s a)) = neighbors (Graph.graph s) x f)

include ht in
omit [Nonempty I] in
theorem eigen (a : ℝ) :
    a ∈ spectrum (Graph.graph s) ↔
      ∃ x : EuclideanSpace ℝ G, x ≠ 0 ∧ op s x = a • x := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨vec f,fun h => hf (congrArg WithLp.ofLp h),PiLp.ext fun g => ?_⟩
    rw [coordinate,ht]
    exact he g
  rintro ⟨x,hx,he⟩
  refine ⟨x.ofLp,fun h => hx (PiLp.ext fun g => congrFun h g),fun g => ?_⟩
  rw [← ht,← coordinate,he]
  rfl

include hd in
omit [Nonempty I] in
theorem nonpositive {a : ℝ} (ha : ∀ y, a*‖y‖^2 ≤ ⟪op s y,y⟫) : a ≤ 0 := by
  let f : G → ℝ := Cayley.ind {1}
  have hi : Independent (fun i x => x * s i) {1} := by
    intro i x hx
    change x * s i ∉ ({1} : Finset G)
    rw [mem_singleton.mp hx,one_mul,mem_singleton]
    exact hd.nontrivial i
  have hn : vec f ≠ 0 := by
    intro h
    have hu := congrArg (fun y : EuclideanSpace ℝ G => y 1) h
    change f 1 = 0 at hu
    simp [f] at hu
  have hh := ha (vec f)
  rw [quadratic,show form (fun i x => x * s i) f = 0 from hi.vanish,mul_zero] at hh
  exact nonpos_of_mul_nonpos_left hh (sq_pos_of_pos (norm_pos_iff.mpr hn))

end
end Multiplicity.Adjacency

