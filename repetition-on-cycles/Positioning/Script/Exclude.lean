import Positioning.Script.Descent
import Positioning.Residue.Select
import Positioning.Residue.Series

/-! The number of old slots and the size of the finite catalogue
can now be fixed before choosing the matrix dimension or the prime. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

open Residue Models.Tower
variable {T : Tower} {A B M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}

open Filter

structure Violation (D : Directions A B M) (J : Type) [Fintype J] (d : ℕ) (δ ε : ℝ)
    (q : ℕ) where
  model : Tower
  sample : Sample model A M J (Fin (q+1)) ε
  rich : Rich sample D (D.vocab q)
  series : Residue.Local sample d
  region : Region model
  large : region.Large sample δ

variable [Nonempty A] [Nonempty M] [Nonempty J] [DecidableEq A] [DecidableEq M] [DecidableEq J]

theorem exclude (D : Directions A B M) (d : ℕ) {δ γ : ℝ} (hd : 0 < δ)
    (hγ : 0 < γ) (hγ' : γ ≤ 1) (hD : (δ/2)⁻¹ * (16*γ) < 1)
    (hA : 1 ≤ γ^24 * (2 * Fintype.card A)) (hJ : 1 ≤ γ^8 * Fintype.card J)
    (hε : 0 ≤ ε) (he : ε ≤ (γ^4)^2/2) :
    ∃ q, IsEmpty (Violation D J d δ ε q) := by
  by_contra! h
  let V (q : ℕ) := Classical.choice (h q)
  let U (q : ℕ) := (V q).region.trial (V q).sample
  have hq : Tendsto (fun q => Fintype.card (U q).slots) atTop atTop := by
    change Tendsto (fun q : ℕ => Fintype.card (Fin (q+1))) atTop atTop
    simp only [Fintype.card_fin]
    exact tendsto_add_atTop_nat 1
  have hs : ∀ᶠ q in atTop, (U q).Short d :=
    .of_forall fun q => (V q).region.short _ (V q).series
  have hl : ∀ f : Test (Base A M) J, ∃ N, ∀ k, ∀ᶠ q in atTop, (U q).Local Prod.fst ε f N k := by
    intro f
    refine ⟨D.radius f,fun k => ?_⟩
    filter_upwards [D.supported f,eventually_ge_atTop k] with q hf hk
    exact (V q).rich.local_test (V q).region f hf (D.places_sub hk)
  obtain ⟨q,hq⟩ := (Trial.high_test U (by positivity) hγ hγ' hD (Stack.rare hA)
    hJ hε he hq hs hl (show 0 < δ^2/32 by positivity)).exists
  obtain ⟨c,hc,x,hx,ht⟩ := (V q).large
  exact ht.not_ge (hq c hc _ _ hx hx)

end
end Multiplicity.Script

