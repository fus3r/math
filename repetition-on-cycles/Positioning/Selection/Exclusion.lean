import Positioning.Selection.Mixing

/-! No population with a dense admissible alphabet can have an
eigenvalue of absolute value at least δ once the block walk mixes
on almost all matrix pairs and the finite cutoff applies. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {A B M J L N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p m : ℕ} [Fact p.Prime] {δ ε t : ℝ}

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L]
    [DecidableEq A] [DecidableEq M] [DecidableEq J] [DecidableEq L]

set_option synthInstance.maxSize 1024

omit [DecidableEq A] in
theorem Typical.miss {I : Type} [Fintype I] {S : Finset (Op A B)} {η : ℝ}
    (h : Typical m S N I p η) [fin : Fintype (Params A B I N (ZMod p))] :
    Draw.miss (fun P : Params A B I N (ZMod p) => Frames.Rule m S P) < η := by
  unfold Typical at h
  unfold Draw.miss
  convert h using 3

theorem bad_pair (w : M → Word B) :
    Draw.miss (fun P : Params A B (Picks A M J L) N (ZMod p) => Good w ε P.1.2) =
      Draw.miss (Good (N := N) (p := p) w ε) := by
  have hh : Draw.Uniform (fun P : Params A B (Picks A M J L) N (ZMod p) => P.1.2) :=
    Draw.Uniform.snd.comp Draw.Uniform.fst
  exact hh (fun x => Layers.flag (¬ Good w ε x))

variable [Nonempty A] [Nonempty M] [Nonempty J] {q : ℕ}

theorem exclude_eigen (U : Population (B × N) m p) (w : M → Word B)
    (hd : 0 < δ) (h : Tuning A J δ ε t) (hr : Ready N (dirs A w) J q m p ε δ t)
    (hg : Draw.miss (Good (N := N) (p := p) w ε) < δ^2/16)
    (hv : Fintype.card (Picks A M J (Fin (q+1))) * Draw.miss U.valid < δ^2/16)
    {a : ℝ} {x : U.E} (ha : δ ≤ |a|) (ha' : |a| ≤ 1) (hx : ‖x‖ = 1)
    (he : U.op x = a • x) : False := by
  let I := Picks A M J (Fin (q+1))
  let Q (P : Params A B I N (ZMod p)) := Frames.Rule m ((dirs A w).vocab q) P
  let Z (P : Params A B I N (ZMod p)) := Good w ε P.1.2
  have hZ : Draw.miss Z < δ^2/16 := (bad_pair w).trans_lt hg
  have hQ : Draw.miss Q < δ^2/16 := hr.catalog.miss
  obtain ⟨b,P,hP,hG,hV,h₁,h₂⟩ := Draw.sample (U.F x) (words w) Q Z U.valid turn
    hd h.radius ha hx (U.symm x) he (fun i j => (U.bound x i j).trans_eq hx) h.budget hQ hZ hv
  refine hr.cutoff.false ⟨U.T,U.E,U.π,U.assign (words w) b P,P,h.positive.le,
    (dirs A w).one_mem q,hr.room,hr.field,hr.char,hP,mix hG,a,x,ha,ha',hx,?_,?_⟩
  · rw [shifts_eq]
    rw [← U.walk_eq _ _ _ _ hV] at h₁
    exact h₁
  rw [← U.test_eq (words w) _ _ _ hV] at h₂
  exact h₂

end
end Multiplicity.Selection

