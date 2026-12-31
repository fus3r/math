import Positioning.Models.Tags

/-! The exact types give a dense orthogonal sum. Only finite sums
are needed for the bad-type estimate. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

namespace Tower
variable {T : Tower} {A B D : T.Place} {x y : T.Point}

theorem dense (T : Tower) : (⨆ b : T.Tag, piece b).topologicalClosure = ⊤ := by
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨D,hd,he,hx'⟩ := maximal hn
  have hh : T.pr D x ∈ ⨆ b : T.Tag, piece b :=
    (le_iSup (fun b : T.Tag => piece b) (tag hd)) (by rwa [piece_tag])
  have hi := (Submodule.mem_orthogonal _ _).mp hx _ hh
  apply he
  rw [← inner_self_eq_zero (𝕜 := ℝ),← pr_symm,pr_left hd hd (below_refl D)]
  exact hi

def Typed (v : T.Tag → T.Point) := ∀ b, v b ∈ piece b

theorem approximate (x : T.Point) {t : ℝ} (ht : 0 < t) :
    ∃ (s : Finset T.Tag) (v : T.Tag → T.Point), Typed v ∧ ‖x - ∑ b ∈ s, v b‖ < t := by
  have hx : x ∈ closure ((⨆ b : T.Tag, piece b : Submodule ℝ T.Point) : Set T.Point) := by
    rw [← Submodule.topologicalClosure_coe,dense]
    exact Submodule.mem_top
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hx _ ht
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hy
  obtain ⟨w,rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  exact ⟨s,fun b => w b,fun b => (w b).property,by rwa [← dist_eq_norm]⟩

namespace Typed
variable {v w : T.Tag → T.Point} (hv : Typed v)
include hv

theorem diagonal (hw : Typed w) (s : Finset T.Tag) :
    ⟪∑ b ∈ s, v b, ∑ b ∈ s, w b⟫ = ∑ b ∈ s, ⟪v b,w b⟫ := by
  rw [sum_inner]
  refine sum_congr rfl fun b hb => ?_
  rw [inner_sum]
  exact sum_eq_single_of_mem b hb (fun c _ h => piece_inner h.symm (hv b) (hw c))

theorem pythagoras (s : Finset T.Tag) : ‖∑ b ∈ s, v b‖^2 = ∑ b ∈ s, ‖v b‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using hv.diagonal hv s

theorem orthogonal {s t : Finset T.Tag} (hd : Disjoint s t) (hw : Typed w) :
    ⟪∑ b ∈ s, v b, ∑ b ∈ t, w b⟫ = 0 := by
  rw [sum_inner]
  refine sum_eq_zero fun b hb => ?_
  rw [inner_sum]
  exact sum_eq_zero fun c hc => piece_inner (fun e : b = c => Finset.disjoint_left.mp hd hb (e.symm ▸ hc)) (hv b) (hw c)

theorem sub (hw : Typed w) : Typed (fun b => v b - w b) :=
  fun b => (piece b).sub_mem (hv b) (hw b)

theorem smul (c : ℝ) : Typed (fun b => c • v b) := fun b => (piece b).smul_mem _ (hv b)

end Typed

end Tower

end
end Multiplicity.Models

