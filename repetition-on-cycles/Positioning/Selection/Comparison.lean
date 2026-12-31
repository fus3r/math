import Positioning.Selection.Spectrum
import Positioning.Selection.Exclusion

/-! The finite population comparison for fixed block words. The
only asymptotic input outside the population is a scalar mixing
estimate on almost all pairs of matrices. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {A B M J L N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p m : ℕ} [Fact p.Prime] {δ ε t : ℝ}

def Expands (B : Type) [Fintype B] [DecidableEq B] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (w : M → Word B),
    ∀ (N : Type) [Fintype N] [DecidableEq N] [Nonempty N], ∀ η : ℝ, 0 < η →
      ∀ᶠ p in atTop, ∀ [Fact p.Prime], Draw.miss (Good (N := N) (p := p) w ε) < η

variable [Nonempty B]

theorem comparison (m : ℕ) (hb : Even (Fintype.card B)) (h : Expands B) (hd : 0 < δ) :
    ∃ (r : ℕ) (c : ℝ), 0 < c ∧
    ∀ (N : Type) [Fintype N] [DecidableEq N] [Nonempty N], r ≤ Fintype.card N →
      ∀ᶠ p in atTop, ∀ [Fact p.Prime], ∀ U : Population (B × N) m p,
        Draw.miss U.valid < c → ∀ v, |⟪U.op v,v⟫| ≤ δ * ‖v‖^2 := by
  obtain ⟨a,j,ha,hj,ε,t,hT⟩ := tune hd
  let _ := NeZero.of_pos ha
  let _ := NeZero.of_pos hj
  obtain ⟨M,_,_,w,hw⟩ := h ε hT.positive
  obtain ⟨q,r,hr⟩ := hT.ready hd (dirs (Fin a) w) hb m
  let I := Picks (Fin a) M (Fin j) (Fin (q+1))
  have hi : 0 < (Fintype.card I : ℝ) := by positivity
  refine ⟨r,(δ^2/16) / Fintype.card I,by positivity,?_⟩
  intro N _ _ _ hn
  filter_upwards [hr N hn,hw N (δ^2/16) (by positivity)] with p hp hg
  intro _ U hu
  have hv := (lt_div_iff₀' hi).mp hu
  exact U.quadratic fun _ ha ha' _ hx he => exclude_eigen U w hd hT hp hg hv ha ha' hx he

end
end Multiplicity.Selection

