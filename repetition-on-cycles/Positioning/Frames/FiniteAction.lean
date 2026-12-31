import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Union

/-!
Distinguish a finite list of projected words at a single point
of a finite permutation representation. Only generator steps on
the selected finite paths have to be prescribed.
-/
namespace Multiplicity.Frames
open Finset
open scoped Classical
noncomputable section

variable {A J : Type}

theorem truncate (s : Finset (FreeGroup A)) (a : A) :
    ∃ ρ : Equiv.Perm s, ∀ x : s, FreeGroup.of a * x.val ∈ s →
      (ρ x).val = FreeGroup.of a * x.val := by
  let p := fun x : s => FreeGroup.of a * x.val ∈ s
  let f : Subtype p → s := fun x => ⟨_,x.property⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))
  let e := Equiv.ofInjective f hf
  refine ⟨e.extendSubtype,fun x hx => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ hx]
  rfl

def Tracks (s : Finset (FreeGroup A)) (ρ : FreeGroup A →* Equiv.Perm s) :=
  ∀ (a : A) (x : s), FreeGroup.of a * x.val ∈ s →
    (ρ (FreeGroup.of a) x).val = FreeGroup.of a * x.val

theorem tracks (s : Finset (FreeGroup A)) : ∃ ρ, Tracks s ρ := by
  choose t ht using truncate s
  exact ⟨FreeGroup.lift t,fun a => by rw [FreeGroup.lift_apply_of]; exact ht a⟩

theorem itinerary (g x : FreeGroup A) : ∃ u : Finset (FreeGroup A),
    ∀ s, u ⊆ s → ∀ ρ, Tracks s ρ → ∀ y : s, y.val = x → (ρ g y).val = g * x := by
  induction g using FreeGroup.induction_on generalizing x with
  | one => exact ⟨∅,by intro s _ ρ _ y hy; simp [hy]⟩
  | of a =>
    refine ⟨{FreeGroup.of a * x},?_⟩
    intro s hs ρ hρ y hy
    rw [hρ a y (by rw [hy]; exact hs (mem_singleton_self _)),hy]
  | inv_of a _ =>
    let z := (FreeGroup.of a)⁻¹ * x
    refine ⟨{z},?_⟩
    intro s hs ρ hρ y hy
    let t : s := ⟨z,hs (mem_singleton_self _)⟩
    have he : FreeGroup.of a * t.val = y.val := by simp [t,z,hy]
    have hh : ρ (FreeGroup.of a) t = y := Subtype.ext
      ((hρ a _ (he.symm ▸ y.property)).trans he)
    rw [map_inv,← hh,← Equiv.Perm.mul_apply,inv_mul_cancel]
    rfl
  | mul g h hg hh =>
    obtain ⟨u,hu⟩ := hg (h*x)
    obtain ⟨v,hv⟩ := hh x
    refine ⟨u ∪ v,?_⟩
    intro s hs ρ hρ y hy
    rw [map_mul,Equiv.Perm.mul_apply,mul_assoc]
    exact hu _ ((union_subset_iff.mp hs).1) _ hρ _ (hv _ ((union_subset_iff.mp hs).2) _ hρ y hy)

theorem distinguish [Fintype J] (g : J → FreeGroup A) :
    ∃ (D : Type) (_ : Fintype D) (ρ : FreeGroup A →* Equiv.Perm D) (x : D),
      ∀ i j, ρ (g i) x = ρ (g j) x → g i = g j := by
  choose t ht using fun j => itinerary (g j) 1
  let s := insert (1 : FreeGroup A) (univ.biUnion t)
  let x : s := ⟨1,mem_insert_self _ _⟩
  obtain ⟨ρ,hρ⟩ := tracks s
  have he (j : J) : (ρ (g j) x).val = g j := by
    simpa only [mul_one] using ht j s
      ((subset_biUnion_of_mem t (mem_univ j)).trans (subset_insert _ _)) ρ hρ x rfl
  exact ⟨s,inferInstance,ρ,x,fun i j h => (he i).symm.trans ((congrArg Subtype.val h).trans (he j))⟩

end
end Multiplicity.Frames

