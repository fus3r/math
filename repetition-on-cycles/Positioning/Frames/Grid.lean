import Positioning.Differences.Determinant

/-! Over the prime field a function of bounded additive degree is
determined by a small grid. The same holds for degree in each variable. -/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {Z W F : Type*} [Fintype Z] {d p : ℕ} [Fact p.Prime]

theorem consecutive {f : ZMod p → ZMod p} (hf : Degree d f)
    (h : ∀ i : ℕ, i ≤ d → f i = 0) : ∀ x, f x = 0 := by
  induction d generalizing f with
  | zero =>
    intro x
    have hz := h 0 le_rfl
    have he := (Vanish.step hf x) 0
    simpa [delta, show f 0 = 0 by simpa using hz] using he
  | succ d ih =>
    have hh := ih (f := delta 1 f) (Vanish.step hf 1)
      (fun i hi => by
        unfold delta
        rw [← Nat.cast_succ,h _ (by omega),h _ (by omega),sub_zero])
    have ht (n : ℕ) : f n = 0 := by
      induction n with
      | zero => exact h 0 (by omega)
      | succ n ih =>
        rw [Nat.cast_succ,sub_eq_zero.mp (hh n),ih]
    exact fun x => ZMod.natCast_zmod_val x ▸ ht x.val

abbrev Grid (Z : Type*) (d : ℕ) := Z → Fin (d+1)

def node (F : Type*) [NatCast F] (i : Grid Z d) : Z → F := fun z => (i z).val

open Function

def Separate (d : ℕ) (f : (Z → ZMod p) → ZMod p) :=
  ∀ (x : Z → ZMod p) (z : Z), Degree d (fun t => f (update x z t))

theorem grid {f : (Z → ZMod p) → ZMod p} (hf : Separate d f)
    (h : ∀ i : Grid Z d, f (node (ZMod p) i) = 0) : ∀ x, f x = 0 := by
  suffices hh : ∀ s : Finset Z, ∀ x, (∀ z ∉ s, ∃ i : Fin (d+1), (i.val : ZMod p) = x z) →
      f x = 0 from fun x => hh univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp at hx
    choose i hi using hx
    exact (show node (ZMod p) i = x from funext hi) ▸ h i
  | @insert z s _ ih =>
    intro x hx
    have hh := consecutive (hf x z) (by
      intro i hi
      apply ih
      intro y hy
      by_cases he : y = z
      · subst y; exact ⟨⟨i,Nat.lt_succ_of_le hi⟩,by simp⟩
      · rw [update_of_ne he]
        exact hx _ (by simp [he,hy])) (x z)
    rwa [update_eq_self] at hh

omit [Fintype Z] in
theorem separate {f : (Z → ZMod p) → ZMod p} (hf : Degree d f) : Separate d f := by
  intro x z
  let L : ZMod p → Z → ZMod p := fun t => update 0 z t
  have he (t : ZMod p) : update x z t = L t + update x z 0 := by
    ext y
    by_cases h : y = z <;> simp [L,h]
  rw [show (fun t => f (update x z t)) = fun t => f (L t + update x z 0)
    from funext (fun t => congrArg f (he t))]
  refine Degree.comp (Vanish.translate hf (update x z 0) : Degree d _) L ?_
  intro a b
  ext y
  by_cases h : y = z <;> simp [L,h]

end
end Multiplicity.Frames

