import Positioning.Words.Involutions
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
For a linear representation, value on the algebraic dual gives faithful
coordinates on each input. A vector acted on by g is evaluated by
pullback of the functional. This commutes with scalar multiplication.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

open Module
variable {K V : Type*} [Group K] [AddCommGroup V] [Module F V]
  (σ : K →* Module.End F V)

def coordinates (F : Type*) [Field F] [Module F V] (v : V) : Dual F V → F := fun l => l v

theorem coord_injective : Function.Injective (coordinates F (V := V)) :=
  fun _ _ h => (Free.chooseBasis F V).eval_injective (LinearMap.ext (congrFun h))

@[simp] theorem coord_zero : coordinates F (0 : V) = 0 := by ext; simp [coordinates]

theorem coord_smul (v : V) (c : F) : coordinates F (c • v) = c • coordinates F v := by
  ext; simp [coordinates]

theorem coord_neg (v : V) : coordinates F (-v) = -coordinates F v := by
  ext; simp [coordinates]

theorem coord_ne {v : V} (h : v ≠ 0) : coordinates F v ≠ 0 := by
  rw [← coord_zero (F := F) (V := V)]
  exact coord_injective.ne h

theorem dual_cancel (g h : K) (hgh : g*h = 1) (l : Dual F V) :
    (σ h).dualMap ((σ g).dualMap l) = l := by
  apply LinearMap.ext
  intro v
  change l (σ g (σ h v)) = l v
  rw [← Module.End.mul_apply,← map_mul,hgh,map_one,Module.End.one_apply]

def dualPerm : K →* Equiv.Perm (Dual F V) where
  toFun g :=
    { toFun := (σ g⁻¹).dualMap
      invFun := (σ g).dualMap
      left_inv := dual_cancel σ _ _ (inv_mul_cancel g)
      right_inv := dual_cancel σ _ _ (mul_inv_cancel g) }
  map_one' := by
    ext l v
    change l ((σ (1:K)⁻¹) v) = l v
    rw [inv_one,map_one,Module.End.one_apply]
  map_mul' := by
    intro g h
    ext l v
    change l ((σ (g*h)⁻¹) v) = l (σ h⁻¹ (σ g⁻¹ v))
    rw [mul_inv_rev,map_mul,Module.End.mul_apply]

theorem move_coord (g : K) (v : V) :
    move (dualPerm σ g) (coordinates F v) = coordinates F (σ g v) := rfl

theorem linear_free {v : V} (hv : v ≠ 0)
    (h : ∀ g, ∀ c : F, σ g v = c • v → g = 1) :
    FreeLine (dualPerm σ) (coordinates F v) := by
  refine ⟨coord_ne hv,fun g c he => h g c (coord_injective (F := F) ?_)⟩
  rwa [coord_smul,← move_coord]

theorem linear_pair {v : V} {b : K} (hv : v ≠ 0) (hb : b*b = 1)
    (hh : σ b v = -v) (h : ∀ g, ∀ c : F, σ g v = c • v → g = 1 ∨ g = b) :
    PairLine (dualPerm σ) b (coordinates F v) := by
  refine ⟨coord_ne hv,hb,by rw [move_coord,hh,coord_neg],fun g c he => h g c (coord_injective (F := F) ?_)⟩
  rwa [coord_smul,← move_coord]

end
end Multiplicity.Words

