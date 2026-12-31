import Positioning.Multiplicity.Cuts

/-!
Changing the core frame at a cut. Multiplication on the left by one
element per class absorbs the changes to the earlier detached letters.
The old input keeps its parameter.
-/
namespace Multiplicity.Stack
open Finset
noncomputable section

variable {A I : Type*} [DecidableEq A] (dir : I → A × Bool) {k : ℕ}
    {p q : Path I k} {D : Finset (Fin k)} {i j : Fin k} {N : ℕ}

variable {K : Type*} [Group K] {u v : Path K k}

theorem rebase (hp : ∀ a ∈ D, u a = v a) (p : Path I k) (N : ℕ) (ω : Key k → K) :
    ∃ η : Key k → K, η none = ω none ∧
      ∀ i, η (key dir N D p i) * before v i = ω (key dir N D p i) * before u i := by
  let c := key dir N D p
  let f := fun i => before u i * (before v i)⁻¹
  have he : ∀ i j, c i = c j → f i = f j := by
    intro i j h
    rcases key_segment dir h with rfl|hs
    · rfl
    · exact hs.ratio hp
  have hn : ∀ i, c i = none → f i = 1 := by
    intro i hi
    have hh := ((key_none dir).mp hi).1.eq hp
    simp [f,hh]
  have hw (a : Key k) : ∃ t : K, (a = none → t = 1) ∧ ∀ i, c i = a → t = f i := by
    by_cases h : ∃ j, c j = a
    · obtain ⟨j,rfl⟩ := h
      exact ⟨f j,hn j,fun i hi => he j i hi.symm⟩
    · exact ⟨1,fun _ => rfl,fun i hi => (h ⟨i,hi⟩).elim⟩
  choose t ht hc using hw
  refine ⟨fun a => ω a * t a, by simp [ht none rfl], fun i => ?_⟩
  change ω (c i) * t (c i) * before v i = ω (c i) * before u i
  rw [hc _ i rfl]
  unfold f; group

theorem forall_frame {P : K → Path K k → Prop} (hp : ∀ a ∈ D, u a = v a)
    (p : Path I k) (N : ℕ) :
    (∀ ω : Key k → K, P (ω none) (fun i => ω (key dir N D p i) * before u i)) ↔
    (∀ ω : Key k → K, P (ω none) (fun i => ω (key dir N D p i) * before v i)) := by
  constructor
  · intro h ω
    obtain ⟨η,he,hη⟩ := rebase dir (u := v) (v := u) (D := D) (fun i hi => (hp i hi).symm) p N ω
    rw [← he,← funext hη]; apply h
  · intro h ω
    obtain ⟨η,he,hη⟩ := rebase dir hp p N ω
    rw [← he,← funext hη]; apply h

end
end Multiplicity.Stack

