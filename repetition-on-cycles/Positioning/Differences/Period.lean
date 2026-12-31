import Positioning.Differences.Degree
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Module.End

/-!
The pth finite difference in characteristic p is the difference
at step p. Applied to the power curve this gives the exponent bound.
-/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {W F I : Type*} [AddCommMonoid W] [Field F] {m n : ℕ} {f g : W → F}

def nextValue (F : Type*) [Field F] : Module.End F (ℕ → F) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem next_pow (f : ℕ → F) (n k : ℕ) : (nextValue F ^ n) f k = f (k+n) := by
  induction n generalizing f with
  | zero => rw [pow_zero,Module.End.one_apply,add_zero]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply,ih]
    change f (k+n+1) = _
    rw [Nat.add_assoc]

theorem diff_pow {f : ℕ → F} (h : Vanish n f) : ((nextValue F - 1)^n) f = 0 := by
  induction n generalizing f with
  | zero => rw [pow_zero,Module.End.one_apply]; exact funext h
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply]
    exact ih (h.step 1)

theorem periodic {p : ℕ} [Fact p.Prime] [CharP F p] {f : ℕ → F} (h : Vanish p f) :
    f p = f 0 := by
  let _ := CharP.of_ringHom_of_ne_zero (algebraMap F (Module.End F (ℕ → F))) p
    (Fact.out : p.Prime).ne_zero
  have he := diff_pow h
  rw [sub_pow_char_of_commute p (Commute.one_right _),one_pow,LinearMap.sub_apply,
    Module.End.one_apply,sub_eq_zero] at he
  simpa only [next_pow,zero_add] using congrFun he 0

end
end Multiplicity.Differences
