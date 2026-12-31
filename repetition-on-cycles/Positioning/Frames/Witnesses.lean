import Positioning.Frames.Feature
import Mathlib.RingTheory.Noetherian.Basic

/-!
A finite family of tests works in every prime characteristic. The
ambient lattice has a fixed finite set of coordinates, independent of
the size of the matrices used to produce any one evaluation.
-/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {Z W F : Type*} [Fintype Z] {d p : ℕ} [Fact p.Prime]

variable {X U : Type*}

theorem finite_span (v : X → Z → ℤ) :
    ∃ s : Finset X, ∀ x, v x ∈ Submodule.span ℤ (Set.range (fun i : s => v i.val)) := by
  let T := Submodule.span ℤ (Set.range v)
  have hc := (Submodule.fg_iff_compact T).mp (IsNoetherian.noetherian T)
  obtain ⟨s,hs⟩ := hc.exists_finset_of_le_iSup (fun i => Submodule.span ℤ {v i})
    Submodule.span_range_eq_iSup.le
  refine ⟨s,fun x => ?_⟩
  have he : T ≤ Submodule.span ℤ (Set.range (fun i : s => v i.val)) := by
    refine hs.trans (iSup_le fun i => iSup_le fun hi => Submodule.span_mono ?_)
    exact Set.singleton_subset_iff.mpr ⟨⟨i,hi⟩,rfl⟩
  exact he (Submodule.subset_span (Set.mem_range_self _))

omit [Fintype Z] in
theorem reduce_span (p : ℕ) [Fact p.Prime] {v : X → Z → ℤ} {x : Z → ℤ}
    (T : Submodule (ZMod p) (Z → ZMod p)) (hx : x ∈ Submodule.span ℤ (Set.range v))
    (h : ∀ i, (fun z => (v i z : ZMod p)) ∈ T) : (fun z => (x z : ZMod p)) ∈ T := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i,rfl⟩ := hy; exact h i
  | zero => simp only [Pi.zero_apply,Int.cast_zero]; exact T.zero_mem
  | add y z _ _ hy hz =>
    simpa only [Pi.add_apply,Int.cast_add] using! T.add_mem hy hz
  | smul a y _ hy =>
    simpa only [Pi.smul_apply,smul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_mul]
      using! T.smul_mem (a : ZMod p) hy

def featureSpan (d : ℕ) (f : U → Z → ZMod p) :=
  Submodule.span (ZMod p) (Set.range (fun u => feature d (f u)))

theorem witnesses (d : ℕ) (v : X → Z → ℤ) :
    ∃ s : Finset X, ∀ (p : ℕ) [Fact p.Prime] {U : Type*} (f : U → Z → ZMod p),
      (∀ i ∈ s, ∃ u, f u = fun z => (v i z : ZMod p)) →
      ∀ x, feature d (fun z => (v x z : ZMod p)) ∈ featureSpan d f := by
  obtain ⟨s,hs⟩ := finite_span (fun x => feature d (v x))
  refine ⟨s,?_⟩
  intro p _ U f h x
  rw [feature_cast]
  apply reduce_span p _ (hs x)
  intro i
  obtain ⟨u,hu⟩ := h i i.property
  exact Submodule.subset_span (Set.mem_range.mpr ⟨u,by rw [hu,feature_cast]⟩)

theorem featureSpan_le {f : U → Z → ZMod p} {v : X → Z → ZMod p}
    (h : ∀ x, feature d (v x) ∈ featureSpan d f) : featureSpan d v ≤ featureSpan d f :=
  Submodule.span_le.mpr (by rintro _ ⟨x,rfl⟩; exact h x)

end
end Multiplicity.Frames

