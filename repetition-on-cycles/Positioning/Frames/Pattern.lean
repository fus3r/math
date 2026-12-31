import Positioning.Frames.Shear
import Positioning.Frames.Observation
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
The symbolic words of §§4 and 7. A base letter is arbitrary in SL.
A block letter is a shear with parameter one or one of two matrices.
Projection forgets the block letters.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

abbrev Step (B : Type) := B × B × Option Bool
abbrev Op (A B : Type) := FreeGroup (A ⊕ Step B)

def proj : Op A B →* FreeGroup A :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

abbrev Base (A B N F : Type) [CommRing F] [Fintype B] [DecidableEq B]
    [Fintype N] [DecidableEq N] :=
  (A → SpecialLinearGroup (B × N) F) × (Bool → Mat N F)

abbrev Params (A B I N F : Type) [CommRing F] [Fintype B] [DecidableEq B]
    [Fintype N] [DecidableEq N] := Base A B N F × (I → Triple (B × N) F)

def coeff (X : Bool → Mat N F) : Option Bool → Mat N F
  | none => 1
  | some a => X a

def block (X : Bool → Mat N F) (s : Step B) : SpecialLinearGroup (B × N) F :=
  if h : s.1 ≠ s.2.1 then shear h (coeff X s.2.2) else 1

def act (P : Base A B N F) : Op A B →* SpecialLinearGroup (B × N) F :=
  FreeGroup.lift (Sum.elim P.1 (block P.2))

structure Pattern (A B I J : Type) where
  label : J → I
  op : J → Op A B

abbrev Readout (J C : Type) := J × Coord C

def moved (D : Pattern A B I J) (P : Params A B I N F) (j : J) :=
  push (act P.1 (D.op j)).val (P.2 (D.label j))

def observed (D : Pattern A B I J) (P : Params A B I N F) (U : Matrix C (B × N) F) :
    Readout J C → F :=
  fun ji => encode (push U (moved D P ji.1)) ji.2

def attainable (D : Pattern A B I J) (C F : Type) [CommRing F] : Set (Readout J C → F) :=
  {z | ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N)
      (P : Params A B I N F) (U : Matrix C (B × N) F), z = observed D P U}

theorem reachable (D : Pattern A B I J) (P : Params A B I N F) (U : Matrix C (B × N) F) :
    observed D P U ∈ attainable D C F := ⟨N,_,_,P,U,rfl⟩

theorem observed_eq (D : Pattern A B I J) (P : Params A B I N F) (U : Matrix C (B × N) F)
    (j : J) (i : Coord C) : observed D P U (j,i) =
      encode (push (U * (act P.1 (D.op j)).val) (P.2 (D.label j))) i := by
  simp only [observed,moved,push_mul]

end
end Multiplicity.Frames

