import Positioning.FixedCayley.Support
import Positioning.FixedCayley.Ratio
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Module

/-! The two geometric series on a single generator. Their powers have
no constant term, including for negative weights. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {n : ℕ} {a r g : ℝ} {U V : Op E}

def ray (U : Op E) (r : ℝ) : Op E := inverse (1-r • U)*U

theorem half_unit {A : Op E} (h : ‖A‖ ≤ 1/2) : IsUnit (1-A) :=
  isUnit_one_sub_of_norm_lt_one (h.trans_lt (by norm_num))

omit [CompleteSpace E] in
theorem half_bound {A B X : Op E} (h : X = A + B*X) (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1/2) :
    ‖X‖ ≤ 2 := by
  have he := norm_add_le_of_le ha (norm_prod hb (le_refl ‖X‖))
  rw [← h] at he
  linarith

omit [CompleteSpace E] in
theorem half_scale (hU : ‖U‖ ≤ 1) (hr : |r| ≤ 1/2) : ‖r • U‖ ≤ 1/2 :=
  (norm_scaled hU _).trans ((mul_one _).le.trans hr)

theorem ray_eq (hU : ‖U‖ ≤ 1) (hr : |r| ≤ 1/2) :
    ray U r = U + (r • U)*ray U r := by
  have h := half_unit (half_scale hU hr)
  have he : (1-r • U)*ray U r = U := by
    rw [ray,← mul_assoc,mul_inverse_cancel _ h,one_mul]
  rw [sub_mul,one_mul] at he
  exact sub_eq_iff_eq_add.mp he

theorem ray_inverse (hU : ‖U‖ ≤ 1) (hr : |r| ≤ 1/2) (hV : V*U = 1) :
    V * ray U r = 1 + r • ray U r := by
  conv_lhs => rw [ray_eq hU hr]
  rw [mul_add,← mul_assoc,hV,mul_smul_comm,hV,smul_mul_assoc,one_mul]

def wordRay (n : ℕ) (u : Word) (r : ℝ) : FieldOp n :=
  fun t i => ray (wordOp n u t i) r

theorem wordRay_supported (n : ℕ) (u : Word) (hr : |r| ≤ 1/2) {P : Word → Prop}
    (hu : ∀ j : ℕ, P (u^(j+1))) : Supported P (wordRay n u r) := by
  let L : Word → Prop := fun w => ∃ j : ℕ, w = u^(j+1)
  have hp : Supported L (wordOp n u) := (Poly.atom u (show L u from ⟨0,(pow_one _).symm⟩)).supported
  have h : Bounded (wordRay n u r) :=
    ⟨2,by norm_num,Eventually.of_forall fun t i =>
      half_bound (ray_eq (wordOp_norm n u t i) hr) (wordOp_norm n u t i)
        (half_scale (wordOp_norm n u t i) hr)⟩
  suffices hh : Supported L (wordRay n u r) by
    apply hh.mono
    rintro _ ⟨j,rfl⟩
    exact hu j
  apply Supported.contract (A := wordOp n u) (B := r • wordOp n u) h
  · exact Eventually.of_forall fun t i =>
      ⟨ray_eq (wordOp_norm n u t i) hr,half_scale (wordOp_norm n u t i) hr⟩
  intro Y hy
  refine hp.add ((hp.smul r).mul hy ?_)
  rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
  exact ⟨i+1+j, by rw [← pow_add,← Nat.add_assoc]⟩

theorem supported_rays (n : ℕ) (hr : |r| ≤ 1/2) :
    Supported (Outer n) (wordRay (n+1) (FreeGroup.of n) r +
      wordRay (n+1) (FreeGroup.of n)⁻¹ r) :=
  (wordRay_supported _ _ hr (fun j => outer_pow n _ (Nat.succ_ne_zero j))).add
    (wordRay_supported _ _ hr (fun j => outer_inv_pow n _ (Nat.succ_ne_zero j)))

end
end FixedCayley
