import Positioning.Cayley.Generated
import Mathlib.GroupTheory.SemidirectProduct

/-!
Right regular representation of a semidirect product in product
coordinates. Averaging over the private subgroup erases the private
part of its own generator, leaving just the core shift.
-/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X G I : Type*} [Group G] [Fintype X]

def cosetPerm (e : G ≃ X) (d : G) : Equiv.Perm X :=
  (e.symm.trans (Equiv.mulRight d)).trans e

def cosetSample {D : Type*} [Group D] [Fintype D] (e : G ≃ X) (ι : D →* G) :
    Resampler X :=
  resample (fun d => cosetPerm e (ι d)) fun f x d =>
    Fintype.expect_equiv (Equiv.mulLeft d) _ _ fun u => by
      change f (e (e.symm (e (e.symm x * ι d)) * ι u)) = f (e (e.symm x * ι (d*u)))
      rw [e.symm_apply_apply,map_mul ι,mul_assoc]

variable [Fintype G] [Fintype I] {D : I → Type*} [∀ i, Fintype (D i)]

def defect (s : I → G) (ι : ∀ i, D i → G) (f : G → ℝ) :=
  𝔼 i, 𝔼 x, f x * (f (x * s i) - 𝔼 d, f (x * ι i d * s i))

def RegularBound (s : I → G) (ι : ∀ i, D i → G) (δ : ℝ) : Prop :=
  ∀ f : G → ℝ, |defect s ι f| ≤ δ * pair f f

theorem RegularBound.compares {s : I → G} {ι : ∀ i, D i → G} {δ : ℝ}
    (h : RegularBound s ι δ) (e : G ≃ X) (Q : I → Resampler X) (R : I → X → X)
    (hq : ∀ i (f : X → ℝ) (x : G), (Q i).avg (f ∘ R i) (e x) =
      𝔼 d, f (e (x * ι i d * s i))) :
    Compares (fun i z => e (e.symm z * s i)) Q R δ := by
  intro f
  have he : defect s ι (f ∘ e) = form (fun i z => e (e.symm z * s i)) f -
      resampledForm Q R f := by
    unfold defect form resampledForm
    rw [← expect_sub_distrib]
    refine expect_congr rfl fun i _ => ?_
    unfold pair
    rw [← expect_sub_distrib]
    refine Fintype.expect_equiv e _ _ fun x => ?_
    simp only [Function.comp_apply,hq,e.symm_apply_apply,mul_sub]
  have hp : pair (f ∘ e) (f ∘ e) = pair f f := Fintype.expect_equiv e _ _ fun _ => rfl
  have hh := h (f ∘ e)
  rw [hp,he,abs_sub_comm] at hh
  exact (le_abs_self _).trans hh

end
end Cayley

