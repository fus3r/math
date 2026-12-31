import Positioning.Selection.Criteria
import Positioning.Script.Specialize

/-! A finite successful sample in the concrete word group. The
ambient label set and the real representation may depend on p. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A B M J L N T E : Type} [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] {m p : ℕ} [Fact p.Prime]
    {ε δ t : ℝ} {D : Directions A B M} {S : Finset (Op A B)}

open Words

abbrev Near (A M J : Type) := ((A × M) × J) ⊕ Bool

def depth (m : ℕ) (I : Type) [Fintype I] := (m+1)^Fintype.card I

def shifts (D : Directions A B M) (P : Params A B (Picks A M J L) N (ZMod p))
    (j : A × M) := Frames.act P.1 (D.token j)

def Mix (D : Directions A B M) (P : Params A B (Picks A M J L) N (ZMod p)) (ε : ℝ) :=
  Mixing (fun j : Idx A M J => Models.shift (shifts D P) j.1) ε

structure Witness (N : Type) [Fintype N] [DecidableEq N] (D : Directions A B M)
    (J L : Type) [Fintype J] [Fintype L] (m p : ℕ) [Fact p.Prime] (S : Finset (Op A B))
    (ε δ t : ℝ) where
  T : Type
  [dec : DecidableEq T]
  [small : Finite T]
  [finite : Fintype (Total m T (B × N) p)]
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [fin : FiniteDimensional ℝ E]
  π : Rep (Total m T (B × N) p) E
  label : Picks A M J L → T
  P : Params A B (Picks A M J L) N (ZMod p)
  nonneg : 0 ≤ ε
  start : 1 ∈ S
  room : Room (B × N) p (depth m (Picks A M J L))
  field : depth m (Near A M J) < p
  char : m < p
  rule : Frames.Rule m S P
  mix : Mix D P ε
  a : ℝ
  x : E
  success : Success (root m T (B × N) p) (shifts D P)
    (fun j => gen m (label j) (P.2 j)) (fun j => localPart m (B × N) p (label j))
    π δ t a x

attribute [instance] Witness.dec Witness.small Witness.finite Witness.normed Witness.inner Witness.fin

namespace Witness
variable (V : Witness N D J L m p S ε δ t)

def labels (l : L) : Near A M J → V.T :=
  Sum.elim (fun a => V.label (.inl a)) (fun s => V.label (.inr (l,s)))

def single (l : L) := privatePart m (B × N) p (V.labels l)

theorem included (l : L) (j : Near A M J) :
    localPart m (B × N) p (V.labels l j) ≤ V.single l :=
  Subgroup.map_mono (Frames.local_le (mem_image_of_mem _ (mem_univ j)))

theorem stable (l : L) (g : CoreGroup (B × N) (ZMod p)) :
    root m V.T (B × N) p g ∈ Subgroup.normalizer (V.single l : Set _) :=
  Layers.normalizes (fun a _ h => rotate_mem a h) _

theorem stops (l : L) : (V.single l).lowerCentralSeries (depth m (Near A M J)+1) = ⊥ := by
  have hh : (m+1)^(univ.image (V.labels l)).card ≤ depth m (Near A M J) :=
    Nat.pow_le_pow_right (by omega) card_image_le
  exact (Layers.short_map ((length_le hh).short V.field) (embed m V.T (B × N) p)).depth

end Witness

end
end Multiplicity.Selection

