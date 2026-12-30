import Positioning.FixedCayley.FreeBound
import Positioning.FixedCayley.ApproxBounds
import Mathlib.Tactic.Module

/-! Exact root Green function at a subcritical point. The radial vector
is the Neumann inverse of a forward shift applied to the root. This
avoids any counting of spheres. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring Real

def edgeAt (u t : ℝ) (n : ℕ) := t⁻¹ + n * beta u t

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {C P : Op E} {e y : E} {u t r : ℝ} {n : ℕ}

theorem radial_eq (hy : y = e + r • C y) (hc : P*C = C) (hp : P e = 0)
    (hs : star C * C = (2*(n:ℝ)) • (1 : Op E) - P) (he : star C e = 0) :
    star C y = r • ((2*(n:ℝ)) • y - (y-e)) := by
  have hh : P y = y-e := by
    conv_lhs => rw [hy]
    rw [map_add,hp,zero_add,ContinuousLinearMap.map_smul_of_tower,← mul_apply_eq_comp,hc]
    exact (sub_eq_iff_eq_add'.mpr hy).symm
  conv_lhs => rw [hy]
  rw [map_add,he,zero_add,ContinuousLinearMap.map_smul_of_tower,← mul_apply_eq_comp,hs,
    sub_apply,smul_apply,one_apply_eq_self,hh]

theorem radial_identity (ht : 0 < t) (hy : y = e + ratio (t*u) • C y)
    (hs : star C y = ratio (t*u) • ((2*(n:ℝ)) • y - (y-e))) :
    gap (edgeAt u t n) (u • (C+star C)) (t • y) = e := by
  let r := ratio (t*u)
  have he : (1+t*u*r)*r = t*u := by
    have hh : t*u*(1-r^2) = r := ratio_eq _
    linarith
  have he' : (1+t*u*r) • (y-e) = (t*u) • C y := by
    rw [sub_eq_iff_eq_add'.mpr hy,smul_smul]
    exact congrArg (fun a : ℝ => a • C y) he
  rw [ContinuousLinearMap.map_smul_of_tower,gap,sub_apply,smul_apply,one_apply_eq_self,smul_apply,
    add_apply,hs,edgeAt,beta]
  calc
    _ = (t*t⁻¹) • y + (1+t*u*r) • (y-e) - (t*u) • C y - (y-e) := by
      unfold r
      module
    _ = e := by rw [he',mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel_right,sub_sub_cancel]

theorem radial_root (hy : y = e + r • C y) (he : star C e = 0) (hn : ‖e‖ = 1) :
    pair y e = 1 := by
  have h : pair (C y) e = pair y (star C e) := by
    rw [pair,pair,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right]
  rw [hy,pair_add_left,pair_self,hn,pair_smul_left,h,he]
  simp [pair]

variable {I : Finset ℕ}
theorem forwardSum_norm (I : Finset ℕ) :
    ‖forwardSum I‖ ≤ √(2*(I.card:ℝ)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sqrt_nonneg _)
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),forwardSum_norm_sq,mul_pow,
    sq_sqrt (by positivity),proj_form (cones_sa I) (cones_sq I)]
  exact sub_le_self _ (sq_nonneg _)

theorem radial_unit (h : 2*(I.card:ℝ)*(t*u)^2 < 1) :
    IsUnit (1 - ratio (t*u) • forwardSum I) := by
  apply isUnit_one_sub_of_norm_lt_one
  have ht := norm_scaled (forwardSum_norm I) (ratio (t*u))
  refine ht.trans_lt ?_
  rw [← sq_lt_sq₀ (by positivity) zero_le_one,mul_pow,sq_sqrt (by positivity),one_pow]
  have hs := pow_le_pow_left₀ (abs_nonneg _) (ratio_abs (t*u)) 2
  rw [sq_abs (t*u)] at hs
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(I.card:ℝ))).trans_lt h

theorem radial_mean (ht : 0 < t) (h : 2*(I.card:ℝ)*(t*u)^2 < 1)
    (hi : IsUnit (gap (edgeAt u t I.card) (freeSum I (fun _ => u)))) :
    mean (inverse (gap (edgeAt u t I.card) (freeSum I (fun _ => u)))) = t := by
  let y := inverse (1 - ratio (t*u) • forwardSum I) root
  have hy : y = root + ratio (t*u) • forwardSum I y := by
    have he := unit_apply_inverse (radial_unit h) root
    rw [sub_apply,one_apply_eq_self,smul_apply] at he
    exact sub_eq_iff_eq_add.mp he
  have hs := radial_eq hy (cones_forwardSum I) (cones_root I) (forwardSum_energy I)
    (forwardSum_star_root I)
  have he : gap (edgeAt u t I.card) (freeSum I (fun _ => u)) (t • y) = root := by
    rw [freeSum_const]
    exact radial_identity ht hy hs
  have hh := inverse_apply_unit hi (t • y)
  rw [he] at hh
  rw [mean,form_pair,hh]
  exact (pair_smul_left t y root).trans (by rw [radial_root hy (forwardSum_star_root I) root_norm,
    mul_one])

end
end FixedCayley
