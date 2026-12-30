import Positioning.FixedCayley.Probability
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.ZMod

/-! Any nontrivial representation sees a nontrivial shear. Conjugation
by the diagonal torus raises that shear to every nonzero square power. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Matrix.SpecialLinearGroup

abbrev Fp (p : Prime) := ZMod (p:ℕ)
abbrev M2 (p : Prime) := Matrix (Fin 2) (Fin 2) (Fp p)

variable {p : Prime} {i j : Fin 2} {V : Type} [AddCommGroup V] [Module ℂ V]

def shear (p : Prime) {i j : Fin 2} (h : i ≠ j) : SL p := transvection h 1

theorem shear_pow (p : Prime) (h : i ≠ j) (m : ℕ) :
    (shear p h)^m = transvection h (m : Fp p) := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero,transvection_coeff_zero]
  | succ m ih => rw [pow_succ,ih,Nat.cast_succ,transvection_add,shear]

theorem shear_period (p : Prime) (h : i ≠ j) : shear p h ^ (p:ℕ) = 1 := by
  rw [shear_pow,ZMod.natCast_self,transvection_coeff_zero]

theorem shear_induction {K : Type} [Field K]
    (π : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) K) V)
    (h : ∀ (i j : Fin 2) (hij : i ≠ j) c, π (transvection hij c) = 1) :
    π.IsTrivial := by
  constructor
  intro g
  refine Matrix.SL2.transvection_induction (fun g => π g = 1) h ?_ g
  intro A B ha hb
  rw [_root_.map_mul,ha,hb,one_mul]

theorem shear_detects (π : Representation ℂ (SL p) V) (hn : ¬π.IsTrivial) :
    ∃ (i j : Fin 2) (h : i ≠ j), π (shear p h) ≠ 1 := by
  by_contra hn'
  have h (i j : Fin 2) (hij : i ≠ j) : π (shear p hij) = 1 :=
    Classical.byContradiction fun he => hn' ⟨i,j,hij,he⟩
  apply hn
  refine shear_induction (K := Fp p) π ?_
  intro i j hij c
  have hh := shear_pow p hij c.val
  rw [ZMod.natCast_zmod_val] at hh
  rw [← hh,map_pow,h,one_pow]

theorem shear_scale {K : Type} [Field K] (h : i ≠ j) (a : K) (ha : a ≠ 0) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) K, transvection h 1 * g = g * transvection h (a^2) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · refine ⟨diag2 a⁻¹ (inv_ne_zero ha),?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul,diag2_coe',transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.single_apply]
    field_simp
  · refine ⟨diag2 a ha,?_⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul,diag2_coe',transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
        Matrix.single_apply]
    field_simp
  · exact (h rfl).elim

theorem shear_transport (h : i ≠ j) (a : Fp p) (ha : a ≠ 0) :
    ∃ g : SL p, shear p h * g = g * shear p h ^ (a^2).val := by
  rw [shear_pow,ZMod.natCast_zmod_val]
  exact shear_scale (K := Fp p) h a ha

end
end FixedCayley
