import Positioning.Frames.Generic
import Positioning.Words.Extension

/-!
Test polynomials may be chosen after the observations. Even the
subgroup in the membership test may depend on the sampled data.
-/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {Z W F : Type*} [Fintype Z] {d p : ℕ} [Fact p.Prime]

variable {U : Type*} {f : U → Z → ZMod p}

theorem scalar (hp : d < p) {g : (Z → ZMod p) → ZMod p} (hg : Degree d g)
    (hz : ∀ u, g (f u) = 0) {y : Z → ZMod p} (hy : feature d y ∈ featureSpan d f) :
    g y = 0 := by
  obtain ⟨c,hc⟩ := interpolate hp hg
  let L : (Grid Z d → ZMod p) →ₗ[ZMod p] ZMod p := Fintype.linearCombination _ c
  have he (x : Z → ZMod p) : L (feature d x) = g x := by
    rw [hc]
    simp only [L,Fintype.linearCombination_apply,smul_eq_mul,mul_comm]
  have hl : featureSpan d f ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,he,hz]
  exact (he _).symm.trans (LinearMap.mem_ker.mp (hl hy))

open Words

theorem transfer {I D : Type*} [Finite I] [Finite D] {m L : ℕ} (hp : L < p)
    {H : Subgroup (Record m I D (ZMod p))} (hH : Length H L)
    {u : (Z → ZMod p) → Record m I D (ZMod p)} (hu : ∀ x, u x ∈ H)
    (hd : Curve 1 0 u) (B : Subgroup (Record m I D (ZMod p)))
    {T : Submodule (ZMod p) (Z → ZMod p)}
    (hm : ∀ x, f x ∈ T) (hr : Rich L T f) (hb : ∀ x, u (f x) ∈ B) :
    ∀ y ∈ T, u y ∈ B := by
  obtain ⟨P,hP⟩ := (LinearMap.id (M := T) (R := ZMod p)).exists_extend
  have he (y) (hy : y ∈ T) : (P y).val = y :=
    congrArg Subtype.val (LinearMap.congr_fun hP (⟨y,hy⟩ : T))
  have hk : Curve 1 0 (fun x : T => u x) := by
    intro w hw
    exact (show Degree (1*w.length) (fun x => (u x).coeff w) from hd w hw).comp
      T.subtype (fun a b => map_add _ _ _)
  have ht := detect hp hH (fun _ => hu _) hk B (by
    intro g hg hg₀ x
    rw [one_mul] at hg
    have hz (v) : g (P (f v)) = 0 := hg₀ _ (by rw [he _ (hm v)]; exact hb v)
    have h' := hg.comp P (map_add P)
    have hh := scalar hp h' hz (hr _ x.property)
    rwa [show P x.val = x from Subtype.ext (he _ x.property)] at hh)
  exact fun y hy => ht ⟨y,hy⟩

end
end Multiplicity.Frames

