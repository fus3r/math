import Positioning.Frames.Lift
import Positioning.Frames.Generic

/-!
Large dimensions admit universal tests. The threshold is chosen
*before* the prime and works in every higher block dimension.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable [Fintype J] [Fintype C]

def Universal (D : Pattern A B I J) (C : Type) [Fintype C] (d : ℕ) {p : ℕ}
    [Fact p.Prime] (P : Params A B I N (ZMod p)) :=
  Rich (Z := Readout J C) d (space D C (ZMod p)) (observed D P)

theorem universal (D : Pattern A B I J) (C : Type) [Fintype C] (d : ℕ) :
    ∃ r : ℕ, ∀ (N : Type) [Fintype N] [DecidableEq N], r ≤ Fintype.card N →
      ∀ p : ℕ, ∀ [Fact p.Prime], ∃ P : Params A B I N (ZMod p), Universal D C d P := by
  obtain ⟨s,hs⟩ := witnesses d (fun x : space D C ℤ => x.val)
  obtain ⟨r,hr⟩ := pack_large D s
  refine ⟨r,?_⟩
  intro N _ _ hn p _
  obtain ⟨Q,hQ⟩ := hr N hn
  let φ := Int.castRingHom (ZMod p)
  let P := changeParams φ Q
  have he (x : space D C ℤ) (hx : x ∈ s) :
      ∃ U, observed D P U = fun i => (x.val i : ZMod p) := by
    obtain ⟨V,hV⟩ := hQ x hx
    refine ⟨V.map φ,?_⟩
    rw [show P = changeParams φ Q from rfl,map_observed,hV]; rfl
  refine ⟨P,fun y hy => ?_⟩
  obtain ⟨x,hx⟩ := lift_observation D (⟨y,hy⟩ : space D C (ZMod p))
  change y = _ at hx
  rw [hx]
  exact hs p (observed (C := C) D P) he x

end
end Multiplicity.Frames

