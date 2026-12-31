import Positioning.Differences.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Matrix.Basic

/-! Degree of vector and matrix valued functions. -/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {W F I : Type*} [AddCommMonoid W] [Field F] {m n : ℕ} {f g : W → F}
open Module
variable {V U : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

def Coordinates (F : Type*) [Field F] [Module F V] (d : ℕ) (u : W → V) :=
  ∀ l : Dual F V, Degree d (fun x => l (u x))

theorem scalar_coordinates (h : Degree m f) : Coordinates F m f := by
  intro l
  have he (x : F) : l x = x * l 1 := by
    simpa using l.map_smul x (1 : F)
  rw [show (fun x => l (f x)) = (fun x => f x * l 1) from funext (fun x => he _)]
  exact h.scale_right _

theorem Coordinates.map {u : W → V} (h : Coordinates F m u) (L : V →ₗ[F] U) :
    Coordinates F m (fun x => L (u x)) := fun l => h (l.comp L)

theorem Coordinates.prod {u : W → V} {v : W → U} (h : Coordinates F m u)
    (k : Coordinates F m v) : Coordinates F m (fun x => (u x,v x)) := by
  intro l
  have he (x : W) : l (u x,v x) =
      (l.comp (LinearMap.inl F V U)) (u x) + (l.comp (LinearMap.inr F V U)) (v x) := by
    simp [← map_add]
  simp only [he]
  exact (h _).add (k _)

theorem Coordinates.pi [Fintype I] (u : W → I → V)
    (h : ∀ i, Coordinates F m (fun x => u x i)) : Coordinates F m u := by
  intro l
  have he (x : W) : l (u x) =
      ∑ i, (l.comp (LinearMap.single (R := F) (φ := fun _ : I => V) i)) (u x i) := by
    simp [← map_sum,Finset.univ_sum_single]
  simp only [he]
  apply Degree.sum
  exact fun i _ => h i _

theorem vector [Fintype I] (u : W → I → F) (h : ∀ i, Degree m (fun x => u x i)) :
    Coordinates F m u := .pi u (fun i => scalar_coordinates (h i))

variable {J K : Type*} [Fintype I] [Fintype J]

def Entries (d : ℕ) (u : W → Matrix I J F) := ∀ i j, Degree d (fun x => u x i j)

theorem Entries.coordinates {u : W → Matrix I J F} (h : Entries m u) :
    Coordinates F m u := by
  have he := Coordinates.pi (F := F) (fun x i j => u x i j)
    (fun i => vector _ (h i))
  exact he.map (Matrix.ofLinearEquiv F).toLinearMap

omit [Fintype I] [Fintype J] in
theorem Entries.mono {u : W → Matrix I J F} (h : Entries m u) (k : m ≤ n) :
    Entries n u := fun i j => (h i j).mono k

omit [Fintype I] [Fintype J] in
theorem entries_const (d : ℕ) (A : Matrix I J F) : Entries d (fun _ : W => A) :=
  fun _ _ => constant _ _

omit [Fintype I] [Fintype J] in
theorem Entries.transpose {u : W → Matrix I J F} (h : Entries m u) :
    Entries m (fun x => (u x).transpose) := fun i j => h j i

omit [Fintype I] in
theorem Entries.mul {u : W → Matrix I J F} {v : W → Matrix J K F}
    (h : Entries m u) (k : Entries n v) : Entries (m+n) (fun x => u x * v x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Degree.sum _ _ fun t _ => (h i t).mul (k t j)

omit [Fintype I] in
theorem Entries.mulVec {u : W → Matrix I J F} (h : Entries m u) (v : J → F) (i : I) :
    Degree m (fun x => (u x).mulVec v i) := by
  simp only [Matrix.mulVec,dotProduct]
  exact Degree.sum _ _ fun j _ => (h i j).scale_right _

end
end Multiplicity.Differences
