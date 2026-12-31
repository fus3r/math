import Positioning.Words.Linear
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
The vector and two symmetric squares in §2. We use matrix coordinates
on the whole ambient space and impose symmetry on admissible inputs.
Symmetry is preserved by every core element.
-/
namespace Multiplicity.Words
open Matrix
open scoped Matrix
noncomputable section

variable {F N : Type*} [Field F] [Fintype N] [DecidableEq N]

abbrev Mat (N F : Type*) := Matrix N N F
abbrev Triple (N F : Type*) := (N → F) × Mat N F × Mat N F
abbrev CoreGroup (N F : Type*) [Fintype N] [DecidableEq N] [Field F] :=
  SpecialLinearGroup N F

def tripleMap (g : Mat N F) : Module.End F (Triple N F) where
  toFun x := (g *ᵥ x.1,g * x.2.1 * gᵀ,g * x.2.2 * gᵀ)
  map_add' x y := by simp [mulVec_add,mul_add,add_mul]
  map_smul' c x := by simp [mulVec_smul]

def tripleAction (N F : Type*) [Fintype N] [DecidableEq N] [Field F] :
    CoreGroup N F →* Module.End F (Triple N F) where
  toFun g := tripleMap g.val
  map_one' := by
    refine LinearMap.ext fun x => ?_
    change tripleMap (1 : Mat N F) x = x
    simp [tripleMap]
  map_mul' := by
    intro g h
    refine LinearMap.ext fun x => ?_
    change tripleMap (g.val * h.val) x = tripleMap g.val (tripleMap h.val x)
    simp [tripleMap,mulVec_mulVec,transpose_mul,mul_assoc]

theorem triple_apply (g : CoreGroup N F) (x : Triple N F) :
    tripleAction N F g x =
      (g.val *ᵥ x.1,g.val * x.2.1 * g.valᵀ,g.val * x.2.2 * g.valᵀ) := rfl

omit [DecidableEq N] in
theorem symmetry {Q : Mat N F} (h : Q.IsSymm) (g : Mat N F) : (g * Q * gᵀ).IsSymm := by
  simp [Matrix.IsSymm,transpose_mul,h.eq,mul_assoc]

theorem right_cancel {X Y A : Mat N F} (h : IsUnit A.det) (he : X*A = Y*A) : X = Y := by
  have hh := congrArg (· * A⁻¹) he
  simpa only [mul_assoc,Matrix.mul_nonsing_inv A h,mul_one] using hh

theorem centralizer {Q R g : Mat N F} (hQ : IsUnit Q.det) (hg : IsUnit g.det)
    {c : F} (hq : g * Q * gᵀ = c • Q) (hr : g * R * gᵀ = c • R) :
    Commute g (R*Q⁻¹) := by
  have he : R*Q⁻¹ * Q = R := by rw [mul_assoc,Matrix.nonsing_inv_mul Q hQ,mul_one]
  change g * (R*Q⁻¹) = R*Q⁻¹ * g
  apply right_cancel hQ
  apply right_cancel (show IsUnit gᵀ.det by simpa using hg)
  calc
    _ = c • R := by rw [mul_assoc g _ Q,he,hr]
    _ = (R*Q⁻¹) * (c • Q) := by rw [Matrix.mul_smul,he]
    _ = _ := by rw [← hq]; simp only [mul_assoc]

end
end Multiplicity.Words

