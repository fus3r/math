import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Vanishing of iterated additive differences. At order zero this means
the function itself vanishes. This convention handles the zero
coefficient once its degree allowance becomes negative.
-/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {W F I : Type*} [AddCommMonoid W] [Field F] {m n : ℕ} {f g : W → F}

def delta (h : W) (f : W → F) : W → F := fun x => f (x+h) - f x

def Vanish : ℕ → (W → F) → Prop
  | 0, f => ∀ x, f x = 0
  | d+1, f => ∀ h, Vanish d (delta h f)

theorem Vanish.step (hf : Vanish (m+1) f) (h : W) : Vanish m (delta h f) := hf h

theorem vanish_zero (n : ℕ) : Vanish n (fun _ : W => (0:F)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro h
    unfold delta
    simpa only [sub_zero] using ih

theorem Vanish.extend (hf : Vanish m f) : Vanish (m+1) f := by
  induction m generalizing f with
  | zero =>
    have he : f = fun _ => 0 := funext hf
    exact he ▸ vanish_zero _
  | succ m ih => exact fun h => ih (hf.step h)

theorem Vanish.mono (hf : Vanish m f) (h : m ≤ n) : Vanish n f := by
  induction h with
  | refl => exact hf
  | step h ih => exact ih.extend

theorem Vanish.translate (hf : Vanish m f) (a : W) :
    Vanish m (fun x => f (x+a)) := by
  induction m generalizing f with
  | zero => exact fun _ => hf _
  | succ m ih =>
    intro h
    unfold delta
    simpa only [delta,add_right_comm _ a h] using ih (hf.step h)

theorem Vanish.add (hf : Vanish m f) (hg : Vanish m g) :
    Vanish m (fun x => f x + g x) := by
  induction m generalizing f g with
  | zero => intro x; dsimp only; rw [hf x,hg x,zero_add]
  | succ m ih =>
    intro h
    have he : delta h (fun x => f x + g x) = fun x => delta h f x + delta h g x := by
      ext; unfold delta; ring
    rw [he]; exact ih (hf.step h) (hg.step h)

theorem Vanish.sub (hf : Vanish m f) (hg : Vanish m g) :
    Vanish m (fun x => f x - g x) := by
  induction m generalizing f g with
  | zero => intro x; dsimp only; rw [hf x,hg x,sub_zero]
  | succ m ih =>
    intro h
    have he : delta h (fun x => f x - g x) = fun x => delta h f x - delta h g x := by
      ext; unfold delta; ring
    rw [he]; exact ih (hf.step h) (hg.step h)

theorem Vanish.sum (s : Finset I) (a : I → W → F) (h : ∀ i ∈ s, Vanish m (a i)) :
    Vanish m (fun x => ∑ i ∈ s, a i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact vanish_zero _
  | @insert i s hi ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert hi]
    exact h.1.add (ih h.2)

theorem Vanish.product (hf : Vanish m f) (hg : Vanish n g) :
    Vanish (m+n-1) (fun x => f x * g x) := by
  induction m generalizing f g n with
  | zero =>
    have he : f = fun _ => 0 := funext hf
    simp only [he,zero_mul]
    exact vanish_zero _
  | succ m ih =>
    induction n generalizing g with
    | zero =>
      have he : g = fun _ => 0 := funext hg
      simp only [he,mul_zero]
      exact vanish_zero _
    | succ n jh =>
      rw [show (m+1)+(n+1)-1 = (m+n)+1 by omega]
      intro h
      have he : delta h (fun x => f x*g x) =
          fun x => delta h f x * g (x+h) + f x * delta h g x := by
        ext; unfold delta; ring
      rw [he]
      exact ((ih (hf.step h) (hg.translate h)).mono (by omega)).add
        ((jh (hg.step h)).mono (by omega))

theorem vanish_const (c : F) : Vanish 1 (fun _ : W => c) := by
  intro _ _
  exact sub_self _

theorem vanish_linear (f : W → F) (h : ∀ a b, f (a+b) = f a + f b) : Vanish 2 f := by
  intro b
  unfold delta
  simpa only [h,add_sub_cancel_left] using (vanish_const (W := W) (f b))

end
end Multiplicity.Differences
