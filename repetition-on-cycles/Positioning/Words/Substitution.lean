import Positioning.Words.Alphabet

/-!
Arbitrary linear substitutions on vector letters, including changes
of dimension. The word truncation only refers to label sequences.
-/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}
open Module
variable {V U T : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup T] [Module F T]

def pull (L : V →ₗ[F] U) (x : I × Dual F U) := (x.1,L.dualMap x.2)

variable (L : V →ₗ[F] U)

theorem pull_allowed (z : Text I (Dual F U)) :
    Allowed m (z.map (pull L)) ↔ Allowed m z := by
  constructor
  · intro h v hv s hs
    have hh := h _ (hv.map (pull L)) s (by
      intro a ha
      obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
      exact hs _ hb)
    rwa [length_map] at hh
  · intro h v hv s hs
    obtain ⟨u,hu,rfl⟩ := infix_map_iff.mp hv
    rw [length_map]
    exact h u hu s (fun a ha => hs _ (mem_map_of_mem ha))

def substRecord (x : ArrayGroup m I V F) : ArrayGroup m I U F where
  coeff := fun z => x.coeff (z.map (pull L))
  base := x.base
  zero _ h := x.zero _ (fun h' => h ((pull_allowed L _).mp h'))

def applyLinear (m : ℕ) (I : Type*) : ArrayGroup m I V F →* ArrayGroup m I U F where
  toFun := substRecord L
  map_one' := by
    ext z
    cases z <;> rfl
  map_mul' := by
    intro x y
    apply Record.eq_of_coeff
    intro z hz
    change (x*y).coeff (z.map (pull L)) = (substRecord L x * substRecord L y).coeff z
    rw [Record.mul_coeff _ _ ((pull_allowed L _).mpr hz),Record.mul_coeff _ _ hz,conv_map]
    rfl

theorem apply_id (x : ArrayGroup m I V F) : applyLinear LinearMap.id m I x = x := by
  ext z
  change x.coeff (z.map (pull (LinearMap.id : V →ₗ[F] V))) = _
  rw [show (pull (LinearMap.id : V →ₗ[F] V) : I × Dual F V → _) = id from rfl,map_id]

theorem apply_comp (R : U →ₗ[F] T) (x : ArrayGroup m I V F) :
    applyLinear R m I (applyLinear L m I x) = applyLinear (R.comp L) m I x := by
  ext z
  change x.coeff ((z.map (pull R)).map (pull L)) = _
  rw [map_map]; rfl

theorem apply_core {K : Type*} [Group K] (σ : K →* Module.End F V) (k : K)
    (x : ArrayGroup m I V F) :
    action (dualPerm σ) m I F k x = applyLinear (σ k) m I x := rfl

variable [DecidableEq I]

theorem apply_atom (i : I) (v : V) :
    applyLinear L m I (atom m i v) = atom m i (L v) := by
  apply Record.eq_of_coeff
  intro z hz
  change (letter m i (coordinates F v)).coeff (z.map (pull L)) =
    (letter m i (coordinates F (L v))).coeff z
  rw [letter_coeff _ ((pull_allowed L _).mpr hz),letter_coeff _ hz]
  have he : put i (coordinates F v) ∘ pull L = put i (coordinates F (L v)) := by
    funext a
    by_cases ha : a.1 = i <;> simp [put,pull,coordinates,ha]
  simp only [rawExp,tensor,map_map,he,length_map]

theorem apply_mem {s : Finset I} {x : ArrayGroup m I V F} (hx : x ∈ generated m s V F) :
    applyLinear L m I x ∈ generated m s U F := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,v,rfl⟩ := hx
    rw [apply_atom]; exact atom_mem hi _
  | one => rw [map_one]; apply Subgroup.one_mem
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

end
end Multiplicity.Words
