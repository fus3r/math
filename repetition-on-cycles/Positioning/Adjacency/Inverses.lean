import Positioning.Deletion.Uniform
import Positioning.Adjacency.Interval

/-! No involutions occur in the original construction. The first
coefficient detects inversion, and the projective stabilizer is trivial. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words
variable {F I D K : Type} [Field F] [DecidableEq I] [Group K] {m : ℕ}

theorem no_inverse (π : K →* Equiv.Perm D) (U : I → D → F) (B : I → K) (i : I)
    (hu : FreeLine π (U i)) (hm : 2 ≤ m) (hf : CharOK F m) :
    gens π m U B i ≠ (gens π m U B i)⁻¹ := by
  intro h
  have he := congrArg SemidirectProduct.left h
  simp only [gens,SemidirectProduct.inv_left,letter_inv hf,act_letter,move_neg] at he
  have ha (d : D) : U i d = -(move (π (B i)⁻¹) (U i)) d := by
    have hh := congrArg (fun u => u.coeff [(i,d)]) he
    simpa only [letter_first (by omega : 0 < m),put,ite_true,Pi.neg_apply] using hh
  have hv : move (π (B i)⁻¹) (U i) = (-1:F) • U i := by
    funext d
    rw [Pi.smul_apply,smul_eq_mul,neg_one_mul,ha d,neg_neg]
  have hb := hu.2 _ _ hv
  rw [hb,map_one,move_one] at hv
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hu.1
  change U i d ≠ 0 at hd
  have hd' := congrFun hv d
  rw [Pi.smul_apply,smul_eq_mul,neg_one_mul] at hd'
  have hn := hf 2 (by decide) hm
  norm_num at hn
  exact mul_ne_zero hn hd (by rw [two_mul,← sub_neg_eq_add,sub_eq_zero]; exact hd')

open Words.Construction MultiplicityAudit.AlphabetCut
variable {M n p : ℕ} [Fact p.Prime] [NeZero n]

theorem oriented_label (hM : 0 < M) (hp : 2*M < p) (i : Letters n p × Construction.K n p) :
    colorStep M n p i ≠ (colorStep M n p i)⁻¹ := by
  intro h
  exact no_inverse (Construction.π n p) (input n p) Prod.snd (packing n p i).val
    i.1.val.property.free (by omega : 2 ≤ 2*M) (char_ok hp) (congrArg Subtype.val h)

end
end Multiplicity.Adjacency

