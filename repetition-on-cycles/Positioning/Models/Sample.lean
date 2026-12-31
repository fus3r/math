import Positioning.Models.Support

/-! The limiting sample. The extra slots use the transported old
inputs, with the common core shift already cancelled. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers

structure Sample (T : Tower) (A F J L : Type) [Fintype A] [Fintype F] [Fintype J] (ε : ℝ) where
  s : ∀ i, A × F → T.K i
  u : ∀ i, Picks A F J L → T.G i
  D : ∀ i, Picks A F J L → Subgroup (T.G i)
  spans : ∀ i, Spans (T.κ i) (T.U i) (u i) (D i)
  nonneg : 0 ≤ ε
  mix : ∀ i, Mixing (fun j : Idx A F J => Models.shift (s i) j.1) ε

variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)

def H (j : Picks A F J L) : T.Place := fun i => W.D i j

def atom (j : Picks A F J L) : T.GroupSeq := fun i => W.u i j

def base (j : Base A F) : T.CoreSeq := fun i => Models.shift (W.s i) j

def privateStep (j : Idx A F J) : T.GroupSeq :=
  fun i => part (T.κ i) (W.s i) (W.u i) j

def letter (j : Idx A F J) : T.GroupSeq := W.privateStep j * T.incl (W.base j.1)

def pair (l : L) : T.GroupSeq := (W.atom (.inr (l,false)))⁻¹ * W.atom (.inr (l,true))

def mask (j : Picks A F J L) : T.Point →L[ℝ] T.Point :=
  ContinuousLinearMap.id ℝ _ - T.pr (W.H j)

def centered (j : Idx A F J) (x : T.Point) :=
  T.act (W.letter j) (W.mask (.inl (pos j)) x)

def test (l : L) (x : T.Point) :=
  W.mask (.inr (l,false)) (T.act (W.pair l) (W.mask (.inr (l,true)) x))

def walk (x : T.Point) := avg fun j => W.centered j x

def slots [Fintype L] (x : T.Point) := avg fun l => W.test l x

theorem member (j : Picks A F J L) : T.Valid (W.H j) :=
  .of_forall fun i => (W.spans i).small j

theorem atom_mem (j : Picks A F J L) : T.Inside (W.atom j) :=
  .of_forall fun i => (W.spans i).small _ ((W.spans i).mem j)

theorem part_mem (j : Idx A F J) : T.Inside (W.privateStep j) :=
  .of_forall fun i => (W.spans i).small _ ((W.spans i).part_mem _ j)

theorem preserves (j : Idx A F J) : T.Preserving (W.letter j) :=
  (W.part_mem j).preserves.mul (incl_preserves _)

theorem pair_mem (l : L) : T.Inside (W.pair l) := by
  filter_upwards [W.atom_mem (.inr (l,false)),W.atom_mem (.inr (l,true))] with i hi hj
  exact (T.U i).mul_mem ((T.U i).inv_mem hi) hj

theorem mask_def (j : Picks A F J L) (x : T.Point) :
    W.mask j x = x - T.pr (W.H j) x := rfl

theorem lift_mask (j : Picks A F J L) {x : T.Point} {f : ∀ i, T.E i} (hx : Lift f x) :
    Lift (fun i => f i - project (T.π i) (W.D i j) (f i)) (W.mask j x) :=
  hx.sub (lift_pr (W.H j) hx)

theorem mask_norm (j : Picks A F J L) (x : T.Point) : ‖W.mask j x‖ ≤ ‖x‖ :=
  le_of_tendsto_of_tendsto (W.lift_mask j (represents x)).norm (represents x).norm
    (.of_forall fun _ => proj_sub _ _ _)

theorem mask_exact (j : Picks A F J L) {D : T.Place} {x : T.Point} (hx : x ∈ T.exactAt D) :
    W.mask j x = if T.Below (W.H j) D then 0 else x := by
  rw [mask_def,exact_iff.mp hx _ (W.member j)]
  split <;> simp

theorem mask_keeps (j : Picks A F J L) {b : T.Tag} {x : T.Point} (hx : x ∈ piece b) :
    W.mask j x ∈ piece b := by
  rw [W.mask_exact j hx]
  split <;> [apply Submodule.zero_mem;exact hx]

theorem mask_symm (j : Picks A F J L) (x y : T.Point) :
    ⟪W.mask j x,y⟫ = ⟪x,W.mask j y⟫ := by
  rw [mask_def,mask_def,inner_sub_left,inner_sub_right,pr_symm]

end Sample

end
end Multiplicity.Models

