import Positioning.Residue.Slot

/-! The exact type argument gives a violating trial on an actual
reduced product as soon as the sampled inequalities hold. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

theorem live_eq {D : T.Place} (h : ∀ᶠ i in along, R.D i = D i) (j : Picks A M J L) :
    W.Live R.D j ↔ W.Live D j := by
  have he : T.Below (W.H j) R.D ↔ T.Below (W.H j) D :=
    ⟨fun hh => (hh.and h).mono fun _ e => e.1.trans_eq e.2,
     fun hh => (hh.and h).mono fun _ e => e.1.trans_eq e.2.symm⟩
  have hn : W.Normalizes R.D j ↔ W.Normalizes D j := by
    constructor <;> intro hh <;> filter_upwards [hh,h] with i hi hi'
    · rwa [← hi']
    · rwa [hi']
  exact and_congr hn (not_congr he)

theorem block_eq {D : T.Place} (h : ∀ᶠ i in along, R.D i = D i) :
    W.block R.D = W.block D := by
  funext x
  simp only [Sample.block,Sample.trim,R.live_eq W h]

theorem check_eq [Fintype L] {D : T.Place} (h : ∀ᶠ i in along, R.D i = D i) :
    W.check R.D = W.check D := by
  funext x
  have he (l : L) : W.Survives R.D l ↔ W.Survives D l :=
    and_congr (R.live_eq W h _) (R.live_eq W h _)
  simp only [Sample.check,Sample.surviving,he]

variable [Fintype L] [Nonempty L] [Nonempty A] [Nonempty M] [Nonempty J]

theorem select {a δ t : ℝ} {x : T.Point} (hd : 0 < δ)
    (ht : 0 < t) (ht' : admissible δ ((δ/2)*(δ^2/64)) t)
    (he : error J ε ≤ t) (ha : δ ≤ |a|) (ha' : |a| ≤ 1) (hx : ‖x‖ = 1)
    (hr : ‖W.walk x - a • x‖ ≤ t) (hf : δ^2/2 ≤ ⟪W.slots x,x⟫) :
    ∃ R : Region T, R.Large W δ := by
  obtain ⟨D,h₁,h₂,u,hu,hn,hs,hq⟩ := W.selection hd (by positivity) ht ht' he ha ha' hx hr hf
  obtain ⟨R,hR⟩ := region h₁ h₂
  rw [← exact_congr hR] at hu
  rw [← R.block_eq W hR] at hs
  rw [← R.check_eq W hR] at hq
  exact ⟨R,R.large W hd ha ha' ⟨u,hu⟩ hn hs hq⟩

end Region

end
end Multiplicity.Residue

