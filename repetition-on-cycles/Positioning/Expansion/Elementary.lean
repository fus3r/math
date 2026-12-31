import Positioning.Expansion.Cost

/-! Uniform control of all block elementary matrices from the fixed
alphabet of elementary matrices with parameters one, X and Y. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words Matrix
open Frames (col col_other col_self)
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime] {c : B}

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {X : Bool → Mat N (ZMod p)} (π : Unitary (CoreGroup (B × N) (ZMod p)) E)
  (x : E) {d : ℝ}

theorem elementary (hb : Fintype.card B = 48) (hp : 4 < p) (hg : Generates X)
    (hd : 0 ≤ d) (he : ∀ s, cost π x (Frames.block X s) ≤ d)
    {i j : B} (hij : i ≠ j) (u : Mat N (ZMod p)) :
    cost π x (Frames.shear hij u) ≤ 2000*d := by
  have hc : Fintype.card (Rows j) = 47 := by
    have hh := Fintype.card_subtype_compl (fun i : B => i = j)
    rw [Fintype.card_subtype_eq,hb] at hh
    exact hh
  have hs {i j : B} (h : i ≠ j) (a : Option Bool) :
      cost π x (Frames.shear h (Frames.coeff X a)) ≤ d := by
    simpa only [Frames.block,dite_eq_left h] using he (i,j,a)
  rw [← single (⟨i,hij⟩ : Rows j)]
  apply relative (group j N p) π x hc hp hg hd
  · intro a
    rw [single]
    exact hs a.property none
  intro b a s
  refine ⟨parallel b (mask b (Frames.coeff X a) s) (by simp [mask]),fun v =>
    parallel_moves b _ v _,?_⟩
  exact parallel_cost (cost π x) b _ s (fun _ h => hs h a) hd hc

end
end Multiplicity.Expansion

