import Positioning.Ultra.Power
import Positioning.Ultra.Freedom

/-! Discharge the local prime-limit hypotheses of the high-frequency
removal theorem from the finite specialized model. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {π : ∀ i, Rep (G i) (E i)} {ρ : Rep (Product G) X}

def Bundle.trial [Fintype L] [Nonempty L] (W : Bundle G B J L) (ρ : Rep (Product G) X) :
    Trial.{0,0,0,0,0} B J where
  group := Product G
  space := X
  slots := L
  walk := W.joint
  rep := ρ
  old := W.tests

theorem Bundle.short [Fintype L] [Nonempty L] (W : Bundle G B J L) (ρ : Rep (Product G) X)
    {m : ℕ} (H : ∀ i, Series (W.walk i) (W.old i) m) : (W.trial ρ).Short m :=
  ⟨W.series H⟩

namespace Bridge
variable (R : Bridge π ρ)
variable [Fintype L] [Nonempty L] [Fintype B] [Nonempty B] [Fintype J] [Nonempty J]
  [DecidableEq B] [DecidableEq J] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, Finite (G i)]
  {W : Bundle G B J L} (V : Fibres W) [∀ i, Fintype (V.core i).K]

theorem local_test {A : Type} [DecidableEq A] (dir : B → A × Bool)
    (rev : Equiv.Perm (B × J))
    (hr : ∀ i, (W.walk i).joint.Reversal rev)
    (hi : ∀ i j, V.gens i (rev j) = V.gens i j) (hu : ∀ i, (V.core i).duplicates)
    {ε : ℝ} (he : 0 ≤ ε) (hm : ∀ i, Mixing (V.core i).shift ε)
    (f : Test B J) (N k : ℕ)
    (hy : ∀ᶠ i in along, Distinct (f.eval (W.walk i) (W.old i)))
    (hd : R.Decay V (fun i => f.eval (W.walk i) (W.old i)))
    (hf : ∀ᶠ i in along, (V.core i).Freedom dir N (f.eval (W.walk i) (W.old i)) (V.gens i) k) :
    (W.trial ρ).Local dir ε f N k := by
  refine ⟨V.limitCore,rev,V.inputs,W.reversal rev hr,V.reverse rev hi,V.duplicate hu,
    fun _ => rfl,V.template dir N f hf,?_⟩
  have hp := R.power V rev hr he hm hy hd
  rw [← show f.eval W.joint W.tests = pushed (fun i => f.eval (W.walk i) (W.old i)) from
    funext (W.eval f)] at hp
  exact hp

end Bridge

end
end Multiplicity.Ultra

