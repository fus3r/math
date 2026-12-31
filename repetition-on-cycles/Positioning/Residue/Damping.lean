import Positioning.Residue.Generators

/-! Any comparison template is private. The orbit estimate therefore
controls every off-diagonal term that survives the slot mask. -/
namespace Multiplicity.Residue
open Filter Topology Subgroup Finset Models Ultra
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Models.Tower
variable {T : Tower}

namespace Region
variable (R : Region T)
variable {A M J L : Type} [Fintype A] [Fintype M] [Fintype J] {ε : ℝ}
  (W : Sample T A M J L ε)

def test (f : Test (Base A M) J) (i : ℕ) := f.eval (R.walkAt W i) ((R.bundle W).old i)

theorem private_test (f : Test (Base A M) J) (i : ℕ) (l : L) :
    R.test W f i l ∈ image (R.D i) (T.U i) (T.U i) := by
  induction f with
  | start =>
    apply mem_image (x := R.oldAt W i l)
    rw [oldAt]
    split
    · rw [Subgroup.coe_mul,Subgroup.coe_inv]
      apply Subgroup.mul_mem
      · exact (T.U i).inv_mem ((W.spans i).small _ (R.take_in W ((W.spans i).mem _)))
      exact (W.spans i).small _ (R.take_in W ((W.spans i).mem _))
    exact Subgroup.one_mem _
  | compare f p j k ih =>
    let g := (R.walkAt W i).run p j * ((R.walkAt W i).run p k)⁻¹
    have hh := private_normal g⁻¹ ih
    rw [transport,inv_inv] at hh
    let y := R.test W f i l
    change transport (f.right (R.walkAt W i)) (y⁻¹*g*y*g⁻¹) ∈ _
    apply private_normal
    rw [mul_assoc y⁻¹ g, mul_assoc y⁻¹]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ ih) hh

variable (P : Inputs W)

theorem off_diagonal [∀ i, Fintype ((R.fibres W P).core i).K]
    (f : Test (Base A M) J) : R.bridge.Decay (R.fibres W P) (R.test W f) := by
  intro l j h a v x hx
  let _ : ∀ i, Fintype (R.core i).range := ‹∀ i, Fintype ((R.fibres W P).core i).K›
  let u i := transport (a i) (R.test W f i l) * (transport (a i) (R.test W f i j))⁻¹
  have hm (i : ℕ) : u i ∈ image (R.D i) (T.U i) (T.U i) :=
    Subgroup.mul_mem _ (private_normal _ (R.private_test W f i l))
      (Subgroup.inv_mem _ (private_normal _ (R.private_test W f i j)))
  have hn : push u ≠ 1 := by
    intro he
    apply h
    exact push_eq.mpr ((push_one.mp he).mono fun _ hi => transport_inj _ (mul_inv_eq_one.mp hi))
  exact R.decay (.of_forall hm) hn hx

variable [Fintype L] [Nonempty L] [Nonempty A] [Nonempty M] [Nonempty J]

variable [DecidableEq A] [DecidableEq M] [DecidableEq J]

theorem local_test (f : Test (Base A M) J) (N k : ℕ)
    (hy : ∀ᶠ i in along, Distinct (R.test W f i))
    (hf : ∀ᶠ i in along, (R.finiteCore W P i).Freedom Prod.fst N (R.test W f i)
      (R.generators W P i) k) : (R.trial W).Local Prod.fst ε f N k := by
  let _ : ∀ i, Fintype ((R.fibres W P).core i).K := fun i =>
    (inferInstance : Fintype (R.core i).range)
  exact R.bridge.local_test (R.fibres W P) Prod.fst (flip A M J) (R.revAt W) (R.reverse W P)
    (R.duplicate W P) W.nonneg (fun i => R.mix W P i) f N k hy (R.off_diagonal W P f) hf

end Region

end
end Multiplicity.Residue

