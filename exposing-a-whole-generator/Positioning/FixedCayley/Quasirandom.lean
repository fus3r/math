import Positioning.FixedCayley.Shear
import Positioning.FixedCayley.Period

/-! The diagonal torus orbit of one nontrivial eigenvalue supplies
at least (p−1)/2 independent vectors. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module

variable {p : Prime} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

abbrev Half (p : Prime) := Fin (((p:ℕ)-1)/2)
def representative (i : Half p) : Fp p := ((i.val+1:ℕ) : Fp p)

theorem representative_ne (i : Half p) : representative i ≠ 0 := by
  intro hi
  have he := congrArg ZMod.val hi
  rw [representative,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at he
  omega

theorem square_inj (p : Prime) : Function.Injective (fun i : Half p => (representative i)^2) := by
  intro i j he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
  · have hh := congrArg ZMod.val h
    simp only [representative,ZMod.val_natCast_of_lt (show i.val+1 < (p:ℕ) by omega),
      ZMod.val_natCast_of_lt (show j.val+1 < (p:ℕ) by omega)] at hh
    exact Fin.ext (by omega)
  · have hh := eq_neg_iff_add_eq_zero.mp h
    rw [representative,representative,← Nat.cast_add] at hh
    have hh' := congrArg ZMod.val hh
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at hh'
    omega

theorem orbit_inj {a : ℂ} (ha : a^((p:ℕ)) = 1) (ha' : a ≠ 1) :
    Function.Injective (fun i : Half p => a ^ (representative i ^ 2).val) := by
  have hm := orderOf_eq_prime ha ha'
  intro i j he
  apply square_inj p
  apply ZMod.val_injective
  apply pow_injOn_Iio_orderOf (x := a) _ _ he <;>
    rw [Set.mem_Iio,hm] <;> exact ZMod.val_lt _

omit [FiniteDimensional ℂ V] in
theorem shear_eigenvalue {i j : Fin 2} {h : i ≠ j} {π : Representation ℂ (SL p) V}
    {a : ℂ} {v : V} (hv : End.HasEigenvector (π (shear p h)) a v) (b : Fp p) (hb : b ≠ 0) :
    ∃ x, End.HasEigenvector (π (shear p h)) (a ^ (b^2).val) x := by
  obtain ⟨g,hg⟩ := shear_transport h b hb
  refine ⟨π g v, End.mem_eigenspace_iff.mpr ?_,?_⟩
  · rw [← End.mul_apply,← _root_.map_mul,hg,_root_.map_mul,End.mul_apply,map_pow,
      hv.pow_apply,map_smul]
  · intro he
    apply hv.2
    rw [← π.inv_self_apply g v,he,map_zero]

theorem half_dim (π : Representation ℂ (SL p) V) (hn : ¬π.IsTrivial) :
    ((p:ℕ)-1)/2 ≤ finrank ℂ V := by
  obtain ⟨i,j,h,he⟩ := shear_detects π hn
  have hp : π (shear p h) ^ (p:ℕ) = 1 := by rw [← map_pow,shear_period,map_one]
  obtain ⟨a,v,hv,ha,ha'⟩ := finite_period p.property.pos hp he
  choose x hx using fun i : Half p => shear_eigenvalue (π := π) hv _ (representative_ne i)
  have hi := End.eigenvectors_linearIndependent' _ _ (orbit_inj ha' ha) x hx
  simpa only [Half,Fintype.card_fin] using hi.fintype_card_le_finrank

theorem quasi_dim (hp : 4 ≤ (p:ℕ)) (π : Representation ℂ (SL p) V) (hn : ¬π.IsTrivial) :
    size p ≤ 4 * (finrank ℂ V:ℝ) := by
  have hh := half_dim π hn
  unfold size
  exact_mod_cast (show (p:ℕ) ≤ 4 * finrank ℂ V by omega)

end
end FixedCayley
