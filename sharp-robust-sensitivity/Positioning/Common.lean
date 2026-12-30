import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

namespace Strip

open Finset
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def flip (i : Fin n) (x : Word n) : Word n := fun j => if j = i then !(x j) else x j

@[simp] theorem flip_same (i : Fin n) (x : Word n) : flip i x i = !(x i) := by
  simp [flip]

theorem flip_other {i j : Fin n} (h : j ≠ i) (x : Word n) : flip i x j = x j := by
  simp [flip, h]

@[simp] theorem flip_flip (i : Fin n) (x : Word n) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem flip_injective (i : Fin n) : Function.Injective (flip i) :=
  Function.Involutive.injective (flip_flip i)

theorem flip_comm (i j : Fin n) (x : Word n) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  unfold flip
  split_ifs <;> rfl

@[simp] theorem flip_ne (i : Fin n) (x : Word n) : flip i x ≠ x := by
  intro h
  have hh := congrFun h i
  simp at hh

def Adj (i : Fin n) (x y : Word n) : Prop := ∃ j, j ≠ i ∧ flip i x = flip j y
def Separated (U : Finset (Word n)) : Prop := ∀ x ∈ U, ∀ i, flip i x ∉ U
def Rigid (U : Finset (Word n)) : Prop :=
  ∀ (i : Fin n) (f : Word n → Bool),
    (∀ x ∈ U, ∀ y ∈ U, Adj i x y → f x = f y) →
    ∀ x ∈ U, ∀ y ∈ U, f x = f y

def cone (z : Fin n → ℂ) : Prop := ∑ i, z i ^ 2 = 0

def gamma (i : Fin n) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun y x => if y = flip i x then (-1 : ℂ) ^ ((univ.filter fun j => j < i ∧ x j = true).card) else 0

def B (z : Fin n → ℂ) : Matrix (Word n) (Word n) ℂ := ∑ i, z i • gamma i

def Independent (z : Fin n → ℂ) (U : Finset (Word n)) : Prop :=
  LinearIndependent ℂ (fun x : U => (B z).col x.val)

end
end Strip
