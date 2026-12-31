import Positioning.Selection.Blocks

/-! Left translates, a symmetric average, and repetition preserve
the scalar mixing estimate used by the finite sample. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J G : Type} [Group G] [Fintype G] [Fintype A] [Fintype M] [Fintype J]
    [Nonempty A] [Nonempty M] [Nonempty J] {ε : ℝ}

def Both (s : M → G) (ε : ℝ) : Prop := Mixing s ε ∧ Mixing (fun j => (s j)⁻¹) ε

omit [Nonempty M] in
theorem Both.translate {s : M → G} (h : Both s ε) (k : G) (u : Bool) :
    Mixing (fun j => sign u (k * s j)) ε := by
  intro f hf
  cases u
  · let d := Equiv.mulRight k⁻¹
    have hh := h.2 (fun x => f (d x)) ((Cayley.mean_perm d f).trans hf)
    rw [Cayley.mean_perm d (fun x => (f x)^2)] at hh
    simpa only [scalar,sign,Bool.false_eq_true,↓reduceIte,mul_inv_rev,d,
      Equiv.coe_mulRight,mul_assoc] using hh
  · refine le_trans (le_of_eq ?_) (h.1 f hf)
    exact Fintype.expect_equiv (Equiv.mulRight k) _ _ fun g => by
      simp only [scalar,sign,ite_true,Equiv.coe_mulRight,mul_assoc]

omit [Nonempty M] in
theorem Both.average {s : M → G} (h : Both s ε) (x : A → G) :
    Mixing (fun j : Idx A M J =>
      Models.shift (fun b => x b.1 * s b.2) j.1) ε := by
  intro f hf
  let z (b : A × Bool) (g : G) := scalar (fun j => sign b.2 (x b.1 * s j)) f g
  have he (g : G) : scalar (fun j : Idx A M J =>
        Models.shift (fun b => x b.1 * s b.2) j.1) f g = 𝔼 b, z b g := by
    rw [scalar,Cayley.mean_prod]
    simp only [Fintype.expect_const]
    rw [Cayley.mean_prod]
    rfl
  simp only [he]
  refine (expect_le_expect fun g _ => Cayley.mean_sq (fun b => z b g)).trans ?_
  rw [expect_comm]
  exact expect_bound fun b => h.translate (x b.1) b.2 f hf

open Words
variable {B N L : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime]

def Good (w : M → Word B) (ε : ℝ) (X : MatPair N p) : Prop := Both (words w X) ε

omit [Nonempty M] in
theorem mix {w : M → Word B} {P : Params A B (Picks A M J L) N (ZMod p)}
    (h : Good w ε P.1.2) : Mix (dirs A w) P ε := by
  rw [Mix,shifts_eq]
  exact Both.average h P.1.1

end
end Multiplicity.Selection

