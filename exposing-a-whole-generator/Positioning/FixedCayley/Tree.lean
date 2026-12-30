import Positioning.FixedCayley.Words
import Positioning.FixedCayley.Forms
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The free model for all prefixes lives on a common ℓ² space.
Root expectations use the real part, as all polynomial coefficients are real. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace ENNReal

abbrev Tree := lp (fun _ : Word => ℂ) 2
abbrev TreeOp := Op Tree

def shiftVec (u : Word) (x : Tree) : Tree :=
  ⟨fun v => x (u⁻¹*v),by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    apply (memℓp_gen_iff hp).mpr
    exact (Equiv.mulLeft u⁻¹).summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))⟩

def shiftIsometry (u : Word) : Tree →ₗᵢ[ℂ] Tree where
  toFun := shiftVec u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp,lp.norm_eq_tsum_rpow hp x]
    exact congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.mulLeft u⁻¹).tsum_eq (fun v => ‖x v‖ ^ (2 : ℝ≥0∞).toReal))

def shift : Word →* TreeOp where
  toFun u := (shiftIsometry u).toContinuousLinearMap
  map_one' := by
    ext x : 1
    apply lp.ext
    funext w
    change x ((1 : Word)⁻¹ * w) = x w
    simp
  map_mul' u v := by
    ext x : 1
    apply lp.ext
    funext w
    change x ((u*v)⁻¹ * w) = x (v⁻¹ * (u⁻¹ * w))
    rw [mul_inv_rev,mul_assoc]

theorem shift_apply (u : Word) (x : Tree) (v : Word) :
    shift u x v = x (u⁻¹*v) := rfl

theorem shift_norm (u : Word) : ‖shift u‖ ≤ 1 :=
  (shiftIsometry u).norm_toContinuousLinearMap_le

theorem shift_norm_vec (u : Word) (x : Tree) : ‖shift u x‖ = ‖x‖ :=
  (shiftIsometry u).norm_map x

theorem shift_star (u : Word) : star (shift u) = shift u⁻¹ := by
  ext x : 1
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  have h := (shiftIsometry u).inner_map_map y (shift u⁻¹ x)
  change ⟪shift u y, (shift u * shift u⁻¹) x⟫_ℂ = _ at h
  rwa [← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at h

def root : Tree := lp.single 2 1 (1:ℂ)
def mean (A : TreeOp) : ℝ := form A root

@[simp] theorem root_norm : ‖root‖ = 1 := by
  rw [root,lp.norm_single (by norm_num),norm_one]

theorem root_pair (x : Tree) : pair x root = (x 1).re := by
  rw [pair_comm,pair,root,lp.inner_single_left]
  simp [RCLike.re_to_complex]

@[simp] theorem mean_zero : mean 0 = 0 := by simp [mean,form_pair,pair]
@[simp] theorem mean_one : mean 1 = 1 := by simp [mean,form_pair]

theorem mean_shift (u : Word) : mean (shift u) = if u = 1 then 1 else 0 := by
  by_cases hu : u = 1
  · simp [hu]
  rw [ite_eq_right hu,mean,form_pair,root_pair,shift_apply,mul_one,root,
    lp.single_apply_ne _ _ _ (inv_ne_one.mpr hu),Complex.zero_re]

@[simp] theorem mean_add (A B : TreeOp) : mean (A+B) = mean A + mean B := by
  simp [mean,form_pair]
@[simp] theorem mean_sub (A B : TreeOp) : mean (A-B) = mean A - mean B := by
  simp [mean,form_pair]
@[simp] theorem mean_smul (x : ℝ) (A : TreeOp) : mean (x • A) = x * mean A := by
  exact pair_smul_left x (A root) root

theorem mean_bound (A : TreeOp) : |mean A| ≤ ‖A‖ := by
  simpa only [mean,root_norm,one_pow,mul_one] using form_bound A root

theorem mean_diff (A B : TreeOp) : |mean A - mean B| ≤ ‖A-B‖ := by
  rw [← mean_sub]; exact mean_bound _

end
end FixedCayley
