import Positioning.Layers.Distance

/-!
A coincidence in a duplicate family forces the private motion of the
matching child to vanish. We use only the indicated orbit-generation
property of the two private elements.
-/
namespace Multiplicity.Layers
open scoped Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]


namespace Chain

variable {κ : K →* G} (A : Chain κ) (ρ : G →* Equiv.Perm X)

theorem core_still {r : ℕ} {x : X} (hx : A.still ρ r x) (g : K) :
    A.still ρ r (ρ (κ g) x) := by
  unfold still
  rw [← A.transport,show sets ρ (κ g) (A.cell ρ r x) = _ from hx g]
  exact hx

theorem on_fibre {r : ℕ} {x : X} {d : G} (hd : d ∈ A.N 0)
    (hx : A.still ρ r x) (h : sets ρ d (A.cell ρ (r+1) x) = A.cell ρ (r+1) x)
    {a : G} (ha : a ∈ rotations κ d) :
    sets ρ a (A.cell ρ (r+1) x) = A.cell ρ (r+1) x := by
  refine closure_fixes (sets ρ) ?_ ha
  rintro _ ⟨g,rfl⟩
  have he : A.cell ρ r x = A.cell ρ r (ρ (κ g)⁻¹ x) := by
    rw [← A.transport,← map_inv]
    exact (hx _).symm
  obtain ⟨b,hb,hb'⟩ := (A.related ρ).mp he
  dsimp only
  rw [conj_apply,act,act,A.transport,← hb',← A.transport ρ (r+1) b]
  rw [A.interchange ρ hd hb,h,A.transport,hb',A.transport,act_cancel]

theorem duplicate {r : ℕ} {x : X} {a b : G} (ha : a ∈ A.N 0) (hb : b ∈ A.N 0)
    (hx : ∀ l, r = l+1 → A.still ρ l x)
    (hs : a ∈ rotations κ (a⁻¹*b))
    (he : A.cell ρ r (ρ a x) = A.cell ρ r (ρ b x)) :
    A.cell ρ r (ρ a x) = A.cell ρ r x := by
  cases r with
  | zero => exact A.shift ρ ha x
  | succ r =>
    rw [← A.transport]
    apply A.on_fibre ρ ((A.N 0).mul_mem ((A.N 0).inv_mem ha) hb) (hx r rfl) _ hs
    rw [act,A.transport,← he,← A.transport,act_cancel']

theorem rise_target {x : X} {a b : G} {j k : K} (ha : a ∈ A.N 0) (hb : b ∈ A.N 0)
    (hu : A.height ρ x < A.height ρ (ρ (a*κ j) x))
    (hv : A.height ρ x < A.height ρ (ρ (b*κ k) x)) :
    A.cell ρ (A.height ρ x) (ρ (a*κ j) x) = A.cell ρ (A.height ρ x) (ρ (b*κ k) x) := by
  apply A.unique ρ (A.smaller ρ hu) (A.smaller ρ hv)
  · rw [A.same_parent ρ ha le_rfl hu.le,A.same_parent ρ hb le_rfl hv.le]
  intro hz
  have hf := A.smaller ρ hu
  rw [hz,act] at hf
  unfold still at hf
  rw [A.shift ρ ha] at hf
  have hg := A.core_still ρ hf j⁻¹
  rw [map_inv,act_cancel'] at hg
  exact A.moved ρ hz.symm (Nat.zero_le _) hg

end Chain

end
end Multiplicity.Layers

