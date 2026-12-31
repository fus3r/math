import Positioning.Frames.Witnesses
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Preserving the span of all tests is a single nonvanishing-minor
condition. Its degree is bounded independently of the field and the
number of choices of projection matrix.
-/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

open Module

variable {Z U J W F : Type*} [Field F] [Fintype Z] [Fintype J] [AddCommMonoid W]
  {d : ℕ}

omit [Fintype Z] in
theorem minor {v : J → Z → F} (h : LinearIndependent F v) [DecidableEq J] :
    ∃ L : (Z → F) →ₗ[F] (J → F), Matrix.of (fun i => L (v i)) = 1 := by
  let L := (Finsupp.linearEquivFunOnFinite F F J).toLinearMap.comp h.repr
  obtain ⟨g,hg⟩ := L.exists_extend
  refine ⟨g,?_⟩
  ext i j
  let y : Submodule.span F (Set.range v) := ⟨v i,Submodule.subset_span (Set.mem_range_self _)⟩
  have he : g (v i) = L y := LinearMap.congr_fun hg y
  rw [Matrix.of_apply,he,Matrix.one_apply]
  change h.repr y j = _
  rw [h.repr_eq_single i y rfl,Finsupp.single_apply]

omit [Fintype J] in
theorem apply_degree (L : (Z → F) →ₗ[F] (J → F)) (j : J) {f : W → Z → F}
    (h : ∀ i, Degree d (fun x => f x i)) : Degree d (fun x => L (f x) j) := by
  have he (x : W) : L (f x) j = ∑ i, f x i * L (Pi.single i 1) j := by
    have hh : f x = ∑ i, f x i • (Pi.single i 1 : Z → F) := by
      ext k
      simp only [← Pi.single_smul',smul_eq_mul,mul_one,Finset.sum_apply]
      exact (Fintype.sum_pi_single k (f x)).symm
    conv => lhs; rw [hh]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [he]
  exact Degree.sum univ (fun i x => f x i * L (Pi.single i 1) j)
    (fun i _ => (h i).scale_right _)

theorem certificate [Fintype U] (v : U → Z → F) :
    ∃ D : (U → Z → F) → F, D v = 1 ∧
      (∀ y, Submodule.span F (Set.range y) ≤ Submodule.span F (Set.range v) → D y ≠ 0 →
        Submodule.span F (Set.range y) = Submodule.span F (Set.range v)) ∧
      (∀ {W : Type*} [AddCommMonoid W] {d : ℕ} (f : W → U → Z → F),
        (∀ i z, Degree d (fun x => f x i z)) →
        Degree (d*Fintype.card Z) (fun x => D (f x))) := by
  obtain ⟨J,a,ha,hs,hb⟩ := exists_linearIndependent' F v
  let _ := Fintype.ofInjective a ha
  obtain ⟨L,hL⟩ := minor hb
  let A (y : U → Z → F) := Matrix.of (fun j => L (y (a j)))
  refine ⟨fun y => (A y).det,by dsimp only; rw [show A v = 1 from hL,Matrix.det_one],?_,?_⟩
  · intro y hy hn
    have hi : LinearIndependent F (y ∘ a) :=
      LinearIndependent.of_comp L (Matrix.linearIndependent_rows_of_det_ne_zero (A := A y) hn)
    refine Submodule.eq_of_le_of_finrank_le hy ?_
    rw [← hs,finrank_span_eq_card hb,← finrank_span_eq_card hi]
    exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a y))
  · intro W _ d f hf
    have he : Entries d (fun x => A (f x)) :=
      fun i j => apply_degree L j (hf (a i))
    have hc := hb.fintype_card_le_finrank
    rw [finrank_pi] at hc
    exact he.det.mono (Nat.mul_le_mul_left d hc)

end
end Multiplicity.Frames

