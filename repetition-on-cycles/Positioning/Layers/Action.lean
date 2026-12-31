import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Group

/-!
Applying core orbits to stabilizers, initially in finite groups.
Orbit generation is used only on the original finite group, before
any passage to a limit.
-/
namespace Multiplicity.Layers
open scoped Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]

def sets (ρ : G →* Equiv.Perm X) : G →* Equiv.Perm (Set X) where
  toFun g := (ρ g).setCongr
  map_one' := by
    apply Equiv.Perm.ext; intro x
    simp
  map_mul' := by
    intro g h
    apply Equiv.Perm.ext; intro x
    simp [Set.image_image,Function.comp_def]

def conj (G : Type*) [Group G] : G →* Equiv.Perm G :=
  (MulAut.toPerm G).comp (MulAut.conj : G →* MulAut G)

theorem conj_apply (x y : G) : conj G x y = x*y*x⁻¹ := rfl

theorem act (ρ : G →* Equiv.Perm X) (g h : G) (x : X) :
    ρ (g*h) x = ρ g (ρ h x) := by rw [map_mul]; rfl

@[simp] theorem act_cancel (ρ : G →* Equiv.Perm X) (g : G) (x : X) :
    ρ g (ρ g⁻¹ x) = x := by rw [← act,mul_inv_cancel,map_one,Equiv.Perm.one_apply]

@[simp] theorem act_cancel' (ρ : G →* Equiv.Perm X) (g : G) (x : X) :
    ρ g⁻¹ (ρ g x) = x := by rw [← act,inv_mul_cancel,map_one,Equiv.Perm.one_apply]

theorem closure_fixes (ρ : G →* Equiv.Perm X) {x : X} {S : Set G}
    (h : ∀ a ∈ S, ρ a x = x) {u : G} (hu : u ∈ Subgroup.closure S) : ρ u x = x := by
  induction hu using Subgroup.closure_induction with
  | mem => exact h _ ‹_›
  | one => rw [map_one]; rfl
  | mul _ _ _ _ h₁ h₂ => rw [act,h₂,h₁]
  | inv a _ ha => rw [← ha,act_cancel',ha]

def Fixed (ρ : G →* Equiv.Perm X) (x : X) := ∀ g, ρ g x = x

variable (κ : K →* G)

def differences (d : G) := Subgroup.closure (Set.range fun g => d⁻¹ * conj G (κ g) d)

def rotations (d : G) := Subgroup.closure (Set.range fun g => conj G (κ g) d)

theorem rigid_move (ρ : G →* Equiv.Perm X) {x : X} {d : G}
    (h : d ∈ differences κ d) (hx : Fixed (ρ.comp κ) x)
    (hy : Fixed (ρ.comp κ) (ρ d x)) : ρ d x = x := by
  refine closure_fixes ρ ?_ h
  rintro a ⟨k,rfl⟩
  have he : ρ (κ k)⁻¹ x = x := by rw [← map_inv]; exact hx _
  rw [act,conj_apply,act,act,he,show ρ (κ k) (ρ d x) = ρ d x from hy _,act_cancel']

theorem difference_fixes (ρ : G →* Equiv.Perm X) {x : X} {d : G}
    (h : d ∈ differences κ d) (hh : ∀ g, ρ (conj G (κ g) d) x = ρ d x) :
    ρ d x = x := by
  refine closure_fixes ρ ?_ h
  rintro a ⟨k,rfl⟩
  rw [act,hh,act_cancel']

end
end Multiplicity.Layers

