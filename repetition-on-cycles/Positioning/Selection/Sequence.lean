import Positioning.Selection.Witness

/-! Prime limits of the successful finite samples, with two distinct
depth bounds for the whole model and for a single slot. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A B M J L N T E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]
    {ε δ t : ℝ} {D : Directions A B M} {S : Finset (Op A B)}

open Words
namespace Sequence
variable {pr : ℕ → ℕ} [∀ i, Fact (pr i).Prime]
  (V : ∀ i, Witness N D J L m (pr i) S ε δ t)
  (hg : Tendsto pr along atTop)

def tower : Tower where
  p := pr
  d := depth m (Picks A M J L)
  n := Fintype.card (B × N)
  r := Nat.card (Tests (Picks A M J L) (B × N) (depth m (Picks A M J L)))
  G i := Total m (V i).T (B × N) (pr i)
  K i := CoreGroup (B × N) (ZMod (pr i))
  E i := (V i).E
  κ i := root m (V i).T (B × N) (pr i)
  U i := privatePart m (B × N) (pr i) (V i).label
  π i := (V i).π
  stage i := concrete (V i).label (V i).π (V i).room le_rfl
  grows := hg

def sample : Sample (tower V hg) A M J L ε where
  u i j := gen m ((V i).label j) ((V i).P.2 j)
  s i := shifts D (V i).P
  D i j := localPart m (B × N) (pr i) ((V i).label j)
  spans i := Models.spans (V i).rule (V i).start (V i).label
  nonneg := (V 0).nonneg
  mix i := (V i).mix

def series : Residue.Local (sample V hg) (depth m (Near A M J)+1) where
  group i l := (V i).single l
  sample i l j := (V i).included l (.inl j)
  old i l s := (V i).included l (.inr s)
  stable i := (V i).stable
  stops i := (V i).stops

end Sequence

end
end Multiplicity.Selection

