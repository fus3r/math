import Positioning.Differences.Degree

/-!
For functions of separate inputs, altering disjoint frozen coordinates
uses up at least one degree of interaction. This will give a test on
the determinant-one torus and a test by low rank substitutions.
-/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {N U W F : Type*} [DecidableEq N] [Field F] {s : Finset N} {d : ℕ}

def patch (t : Finset N) (x y : N → U) (i : N) := if i ∈ t then x i else y i

def Interaction : ℕ → Finset N → ((N → U) → F) → Prop
  | 0, _, f => ∀ x, f x = 0
  | k+1, s, f => ∀ t, t ⊆ s → ∀ u v,
    Interaction k t (fun x => f (patch t x u) - f (patch t x v))

variable [AddCommGroup W]

theorem patch_sum (a : N → U → W) {t : Finset N} (ht : t ⊆ s) (x u : N → U) :
    (∑ i ∈ s, a i (patch t x u i)) =
      (∑ i ∈ t, a i (x i)) + ∑ i ∈ s \ t, a i (u i) := by
  rw [← sum_sdiff (f := fun i => a i (patch t x u i)) ht,add_comm]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun i hi => by rw [patch,ite_eq_left hi])
    (sum_congr rfl fun i hi => by rw [patch,ite_eq_right (mem_sdiff.mp hi).2])

theorem interaction_sum {f : W → F} (h : Vanish d f) (s : Finset N)
    (a : N → U → W) : Interaction d s (fun x => f (∑ i ∈ s, a i (x i))) := by
  induction d generalizing f s with
  | zero => intro x; exact h _
  | succ d ih =>
    intro t ht u v
    simp only [patch_sum a ht]
    let b := ∑ i ∈ s \ t, a i (u i)
    let c := ∑ i ∈ s \ t, a i (v i)
    have he : Vanish d (fun x => f (x+b) - f (x+c)) := by
      have hh := (h.step (b-c)).translate c
      simp only [delta,add_assoc,add_sub_cancel] at hh
      exact hh
    exact ih he t

end
end Multiplicity.Differences
