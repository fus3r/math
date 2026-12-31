import Positioning.Blocks.Gauss
import Positioning.Blocks.Eliminate
import Positioning.Blocks.Commutator

/-! Bounded generation in seminorm form, with no dependence on the
size of a block or on the size of the field. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

variable [Fintype F] [Nonempty N]

omit [Fintype F] [Nonempty N] in
theorem det_unit {x : Mat N F} (h : x.det = 1) : IsUnit x :=
  (isUnit_iff_isUnit_det _).mpr (by rw [h]; exact isUnit_one)

theorem Cheap.corner (hc : Cheap f d) (hij : i ≠ j) (hn : Fintype.card N < Fintype.card F)
    (x : Mat N F) (hx : x.det = 1) : Price f i x (72*d) := by
  let e := Fintype.equivFin N
  let : LinearOrder N := LinearOrder.lift' e e.injective
  have hb : Below univ x := fun k hk => (hk (mem_univ _)).elim
  obtain ⟨l,r,hl,hr,hu⟩ := hb.finish (fun _ _ k hk => (hk (mem_univ k)).elim) hx
  have ht : (l*x*r).det = 1 := by rw [det_mul,det_mul,hl.lower_det,hr.lower_det,hx,one_mul,one_mul]
  obtain ⟨v,u,hv,hu,he⟩ := upper_split hu ht
  let L := (det_unit hl.lower_det).unit
  let R := (det_unit hr.lower_det).unit
  have hL : Uni OrderDual.toDual L.val := hl
  have hR : Uni OrderDual.toDual R.val := hr
  have hi := OrderDual.toDual.injective (α := N)
  obtain ⟨a,b,hab⟩ := (hL.inv hi).comm hi (L⁻¹).isUnit hn
  obtain ⟨c,q,hcq⟩ := diagonal_comm hv
  obtain ⟨s,t,hst⟩ := hu.comm Function.injective_id (det_unit hu.upper_det) hn
  obtain ⟨m,n,hmn⟩ := (hR.inv hi).comm hi (R⁻¹).isUnit hn
  have ha : x = (L⁻¹).val * (diagonal v * u) * (R⁻¹).val := by
    rw [← he]
    change x = (L⁻¹).val * (L.val*x*R.val) * (R⁻¹).val
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul,
      Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  rw [ha,hab,hcq,hst,hmn,show 72*d = 18*d + (18*d+18*d) + 18*d by ring]
  exact ((hc.commutator hij a b).mul
    ((hc.commutator hij c q).mul (hc.commutator hij s t))).mul (hc.commutator hij m n)

theorem bound (hb : Fintype.card B = 48) (hn : Fintype.card N < Fintype.card F)
    (hd : 0 ≤ d) (hc : Cheap f d) (g : Big B N F) : f g ≤ 4776*d := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have he : Done univ g := fun k hk => (hk (mem_univ k)).elim
  have ht := he.eliminate hc hd (fun i => by
    obtain ⟨j,hj⟩ := exists_ne i
    exact hc.corner hj.symm hn)
  norm_num [hb] at ht
  exact ht

end
end Multiplicity.Blocks

