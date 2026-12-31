import Positioning.Expansion.Elementary
import Positioning.Blocks.Bound

/-! Uniform displacement bound for all representations of the core. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Words Matrix
open Frames (col col_other col_self)
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime] {c : B}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nonempty N]

theorem whole (π : Unitary (CoreGroup (B × N) (ZMod p)) E) (x : E)
    {X : Bool → Mat N (ZMod p)} (hb : Fintype.card B = 48)
    (hp : 4 < p) (hn : Fintype.card N < p) (hg : Generates X)
    {d : ℝ} (hd : 0 ≤ d) (he : ∀ s, cost π x (Frames.block X s) ≤ d)
    (g : CoreGroup (B × N) (ZMod p)) : cost π x g ≤ 9552000*d := by
  have hc : Blocks.Cheap (cost π x) (2000*d) := fun h u =>
    elementary π x hb hp hg hd he h u
  have ht := Blocks.bound hb (by rw [ZMod.card]; exact hn) (by positivity) hc g
  linarith

end
end Multiplicity.Expansion

