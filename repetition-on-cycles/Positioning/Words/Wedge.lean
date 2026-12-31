import Positioning.Words.Probe
import Mathlib.Algebra.Module.Pi

/-!
The split forced by a pair: a cut before the pair cancels on the
right, a cut after the pair cancels on the left. Only a cut between
the two entries survives.
-/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

theorem front_conv_two (a b : A) (f g : Raw A F) :
    front b (front a (conv f g)) =
      f [] • front b (front a g) + (f [a] • front b g + conv (front b (front a f)) g) := by
  rw [conv_front]
  change f [] • front b (front a g) + front b (conv (front a f) g) = _
  rw [conv_front]
  rfl

variable {p : List (A × A)} {f g : Raw A F}

theorem split_empty (hf : Exchange f) (hg : Exchange (probe p g)) (a b : A) :
    probe ((a,b)::p) (conv f g) [] =
      f [a] * probe p g [b] - f [b] * probe p g [a] := by
  have he : front b (front a f) = front a (front b f) := funext (hf [] a b)
  change probe p (conv f g) [a,b] - probe p (conv f g) [b,a] = _
  rw [← probe_front,← probe_front,← probe_front p (conv f g) b [a],
    ← probe_front p (front b (conv f g)) a [],front_conv_two,front_conv_two,he]
  have hu : probe p g [a,b] = probe p g [b,a] := hg [] a b []
  simp only [probe_add,probe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,probe_front,hu]
  ring

theorem split_pair (hf : Exchange f) (hg : Exchange (probe p g)) (a b : A) (z : List A) :
    probe ((a,b)::p) (conv f g) z =
      f (z++[a]) * probe p g [b] - f (z++[b]) * probe p g [a] := by
  induction z generalizing f with
  | nil => exact split_empty hf hg _ _
  | cons x z ih =>
    have h' : Exchange (front x f) := fun u u₁ u₂ w => hf (x::u) u₁ u₂ w
    have hz : probe ((a,b)::p) (front x g) z = 0 := by
      rw [probe_front]
      exact sub_eq_zero.mpr (hg (x::z) a b [])
    rw [← probe_front,conv_front,probe_add,probe_smul,Pi.add_apply,Pi.smul_apply,hz,
      smul_zero,zero_add,ih h']
    rfl

def det (X Y : A → F) (a b : A) := X a * Y b - X b * Y a

def Apart (X Y : A → F) : Prop := ∃ a b, det X Y a b ≠ 0

theorem prepend {X Y : A → F} {c : ℕ → F} (h : Along (probe p g) Y c)
    (a b : A) : Along (probe ((a,b)::p) (conv (rawExp X) g)) X
      (fun n => c 1 * det X Y a b / (n+1).factorial) := by
  intro z
  rw [split_pair (exp_along X).exchange h.exchange,h [b],h [a]]
  simp only [det,rawExp,tensor_append,tensor_cons,tensor_nil,mul_one,length_append,
    length_singleton]
  ring

end
end Multiplicity.Words

