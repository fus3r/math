import Positioning.Words.Convolution
import Positioning.Words.Language

/-!
The private group. A word group element is specified by its tensor
coordinates on allowed strings with constant coefficient one. We use
an ambient space of scalar arrays. The concrete generators live in
the subspace of multilinear arrays on the dual coordinates.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

@[ext] structure Record (m : ℕ) (I D F : Type*) [Field F] where
  coeff : Raw (I × D) F
  base : coeff [] = 1
  zero : ∀ w, ¬Allowed m w → coeff w = 0

namespace Record

def cut (m : ℕ) (f : Raw (I × D) F) (h : f [] = 1) : Record m I D F := by
  classical
  exact ⟨fun w => if Allowed m w then f w else 0,by simp [h],fun _ ht => ite_eq_right ht⟩

theorem cut_eq {f : Raw (I × D) F} {h : f [] = 1} {w : Text I D} (hw : Allowed m w) :
    (cut m f h).coeff w = f w := ite_eq_left hw

theorem eq_of_coeff {x y : Record m I D F}
    (h : ∀ w, Allowed m w → x.coeff w = y.coeff w) : x = y := by
  ext w
  by_cases hw : Allowed m w
  · exact h w hw
  · rw [x.zero w hw,y.zero w hw]

instance : One (Record m I D F) := ⟨⟨delta,rfl,by
  intro w h
  cases w with
  | nil => exact (h allowed_nil).elim
  | cons => rfl⟩⟩

@[simp] theorem one_coeff : (1 : Record m I D F).coeff = delta := rfl
attribute [simp] base

instance : Mul (Record m I D F) := ⟨fun x y =>
  cut m (conv x.coeff y.coeff) (by simp)⟩

theorem mul_coeff (x y : Record m I D F) {w : Text I D} (h : Allowed m w) :
    (x*y).coeff w = conv x.coeff y.coeff w := cut_eq h

theorem mul_assoc' (x y z : Record m I D F) : x*y*z = x*(y*z) := by
  apply eq_of_coeff
  intro w hw
  rw [mul_coeff _ _ hw,mul_coeff _ _ hw]
  exact (conv_congr (fun _ hv => mul_coeff x y (hw.infix hv)) (fun _ _ => rfl)).trans
    ((congrFun (conv_assoc _ _ _) w).trans
      (conv_congr (fun _ _ => rfl) (fun _ hv => (mul_coeff y z (hw.infix hv)).symm)))

instance : Monoid (Record m I D F) where
  mul_assoc := mul_assoc'
  one_mul x := eq_of_coeff fun _ hw => by rw [mul_coeff _ _ hw,one_coeff,delta_conv]
  mul_one x := eq_of_coeff fun _ hw => by rw [mul_coeff _ _ hw,one_coeff,conv_delta]

theorem cut_mul {f g : Raw (I × D) F} (h : f [] = 1) (k : g [] = 1) :
    cut m f h * cut m g k = cut m (conv f g) (by simp [h,k]) := by
  apply eq_of_coeff
  intro w hw
  rw [mul_coeff _ _ hw,cut_eq hw]
  exact conv_congr (fun _ hv => cut_eq (hw.infix hv)) (fun _ hv => cut_eq (hw.infix hv))

theorem witness {x : Record m I D F} (h : x ≠ 1) :
    ∃ w, Allowed m w ∧ w ≠ [] ∧ x.coeff w ≠ 0 := by
  by_contra! hh
  apply h
  apply eq_of_coeff
  intro w hw
  cases w with
  | nil => exact x.base
  | cons => exact hh _ hw (by simp)

end Record

end
end Multiplicity.Words

