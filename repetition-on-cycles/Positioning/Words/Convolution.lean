import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.Infix

/-!
Scalar coordinates on the free associative algebra. Convolution on
arbitrary words is defined by peeling off the first coordinate. The
quotient by the forbidden words will only need the values on infixes.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} 

abbrev Raw (A F : Type*) := List A → F

def front (x : A) (f : Raw A F) : Raw A F := fun w => f (x :: w)

def pref (z : List A) (f : Raw A F) : Raw A F := fun w => f (z ++ w)

@[simp] theorem front_apply (x : A) (f : Raw A F) (w : List A) :
    front x f w = f (x :: w) := rfl
@[simp] theorem pref_nil (f : Raw A F) : pref [] f = f := rfl
@[simp] theorem pref_cons (x : A) (z : List A) (f : Raw A F) :
    pref (x::z) f = pref z (front x f) := rfl

variable [Field F]

def delta : Raw A F
  | [] => 1
  | _::_ => 0

def conv (f g : Raw A F) : Raw A F
  | [] => f [] * g []
  | x::w => f [] * g (x :: w) + conv (front x f) g w

@[simp] theorem conv_nil (f g : Raw A F) : conv f g [] = f [] * g [] := rfl
theorem conv_cons (f g : Raw A F) (x : A) (w : List A) :
    conv f g (x::w) = f [] * g (x::w) + conv (front x f) g w := rfl

theorem conv_front (f g : Raw A F) (x : A) :
    front x (conv f g) = f [] • front x g + conv (front x f) g := rfl

theorem conv_add (f g h : Raw A F) : conv (f+g) h = conv f h + conv g h := by
  funext w
  induction w generalizing f g with
  | nil => exact add_mul _ _ _
  | cons x w ih =>
    rw [conv_cons,show front x (f+g) = front x f + front x g from rfl,ih]
    simp only [Pi.add_apply,conv_cons,add_mul]
    exact add_add_add_comm _ _ _ _

theorem conv_smul (c : F) (f g : Raw A F) : conv (c • f) g = c • conv f g := by
  funext w
  induction w generalizing f with
  | nil => exact mul_assoc _ _ _
  | cons x w ih =>
    rw [conv_cons,show front x (c • f) = c • front x f from rfl,ih]
    simp only [Pi.smul_apply,smul_eq_mul,conv_cons,mul_add,mul_assoc]

theorem conv_assoc (f g h : Raw A F) : conv (conv f g) h = conv f (conv g h) := by
  funext w
  induction w generalizing f with
  | nil => exact mul_assoc _ _ _
  | cons x w ih =>
    rw [conv_cons,conv_nil,conv_front,conv_add,conv_smul,Pi.add_apply,ih,
      conv_cons,conv_cons,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_add,add_assoc]

@[simp] theorem conv_zero (g : Raw A F) : conv 0 g = 0 := by
  funext w
  induction w with
  | nil => exact zero_mul _
  | cons x w ih =>
    rw [conv_cons,show front x (0 : Raw A F) = 0 from rfl,ih,Pi.zero_apply,zero_mul,zero_add,Pi.zero_apply,Pi.zero_apply]

@[simp] theorem delta_conv (g : Raw A F) : conv delta g = g := by
  funext w
  cases w with
  | nil => exact one_mul _
  | cons x w =>
    rw [conv_cons,show front x (delta : Raw A F) = 0 from rfl,conv_zero,Pi.zero_apply,
      add_zero,delta,one_mul]

@[simp] theorem conv_delta (f : Raw A F) : conv f delta = f := by
  funext w
  induction w generalizing f with
  | nil => exact mul_one _
  | cons x w ih => rw [conv_cons,delta,mul_zero,zero_add,ih,front_apply]

theorem conv_sum (f g : Raw A F) (w : List A) : conv f g w =
    ∑ k ∈ Finset.range (w.length+1), f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp
  | cons x w ih =>
    rw [length_cons,Finset.sum_range_succ',conv_cons,ih]
    simp only [take_succ_cons,drop_succ_cons,front_apply,take_zero,drop_zero]
    exact add_comm _ _

theorem conv_congr {f f' g g' : Raw A F} {w : List A}
    (hf : ∀ v, v <:+: w → f v = f' v) (hg : ∀ v, v <:+: w → g v = g' v) :
    conv f g w = conv f' g' w := by
  rw [conv_sum,conv_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [hf _ (take_prefix k w).isInfix,hg _ (drop_suffix k w).isInfix]

theorem conv_nonzero {f g : Raw A F} {w : List A} (h : conv f g w ≠ 0) :
    ∃ u v, u ++ v = w ∧ f u ≠ 0 ∧ g v ≠ 0 := by
  rw [conv_sum] at h
  obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨_,_,take_append_drop k w,(mul_ne_zero_iff.mp hk)⟩

end
end Multiplicity.Words
