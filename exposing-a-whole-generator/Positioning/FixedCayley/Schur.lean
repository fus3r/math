import Positioning.FixedCayley.Forms

/-! Complete Schur test by a quadratic-form argument. We will verify the
slightly stronger bulk condition D - W ≥ w/2 on the whole space. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def correction (D W : Op E) := D * inverse (D-W) * D - D

theorem correction_left {D W : Op E} (h : IsUnit (D-W)) :
    correction D W = W * inverse (D-W) * D := by
  have he : (D-W) * inverse (D-W) * D = D := by rw [mul_inverse_cancel _ h,one_mul]
  rw [sub_mul,sub_mul] at he
  unfold correction
  exact sub_eq_of_eq_add (by rw [← sub_eq_iff_eq_add',he])

theorem correction_right {D W : Op E} (h : IsUnit (D-W)) :
    correction D W = D * inverse (D-W) * W := by
  have he : D * inverse (D-W) * (D-W) = D := by
    rw [mul_assoc,inverse_mul_cancel _ h,mul_one]
  rw [mul_sub] at he
  unfold correction
  exact sub_eq_of_eq_add (by rw [← sub_eq_iff_eq_add',he])

theorem correction_expand {D W : Op E} (h : IsUnit (D-W)) :
    correction D W = W + W * inverse (D-W) * W := by
  have he : W * inverse (D-W) * (D-W) = W := by
    rw [mul_assoc,inverse_mul_cancel _ h,mul_one]
  rw [mul_sub] at he
  rw [correction_left h]
  exact (sub_eq_iff_eq_add.mp he)

variable [FiniteDimensional ℂ E] {A W : Op E} {w z ℓ : ℝ} (hA : IsSelfAdjoint A)

theorem correction_form (W : Op E) (z w : ℝ) (x : E) :
    form (correction (clip hA z w) W) (cut hA (z-w) x) =
      w^2 * form (inverse (clip hA z w-W)) (cut hA (z-w) x) -
      w * ‖cut hA (z-w) x‖^2 := by
  rw [correction,form_sub,form_sandwich (clip_sa hA z w),
    form_pair (clip hA z w), ← mul_apply_eq_comp,clip_cut,smul_apply,form_rsmul,
    pair_smul_left,pair_self]

theorem cut_pair (b : ℝ) (x : E) : pair (cut hA b x) x = ‖cut hA b x‖^2 :=
  cut_form hA b x

theorem schur_form (hW : IsSelfAdjoint W) (hw : 0 < w)
    (hb : Lower (clip hA z w - W) (w/2)) (x : E) :
    form (A+W) x - z * ‖x‖^2 ≤
      form (A + cut hA (z-w) * correction (clip hA z w) W * cut hA (z-w))
        (cut hA (z-w) x) - z * ‖cut hA (z-w) x‖^2 := by
  let D := clip hA z w
  let P := cut hA (z-w)
  have hD : IsSelfAdjoint (D-W) := (clip_sa hA z w).sub hW
  have hu := lower_unit hD (half_pos hw) hb
  have hi := inverse_test hD (hb.mono (by positivity)) hu x (w • P x)
  rw [pair_smul_left,show pair (P x) x = _ from cut_pair hA (z-w) x,form_rsmul,form_sub] at hi
  have hp := congrArg (fun T => form T x) (clip_split hA z w)
  simp only [form_sub,form_gap,form_sandwich (cut_sa hA _),form_smul,form_one] at hp
  rw [form_add,form_add,form_sandwich (cut_sa hA _),← mul_apply_eq_comp,cut_sq,correction_form]
  unfold P D at hi
  linarith

theorem schur_count (hW : IsSelfAdjoint W) (hw : 0 < w)
    (hb : Lower (clip hA z w - W) (w/2)) (hl : 0 ≤ ℓ) :
    countAbove (A+W) (z+ℓ) ≤ countAbove
      (A + cut hA (z-w) * correction (clip hA z w) W * cut hA (z-w)) (z+ℓ) := by
  apply countAbove_map (cut hA (z-w)).toLinearMap
  intro x hx
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (cut_contract hA (z-w) x) 2) hl
  simp only [ContinuousLinearMap.coe_coe]
  linarith [schur_form hA hW hw hb x]

theorem schur_upper (hW : IsSelfAdjoint W) (hw : 0 < w)
    (hb : Lower (clip hA z w - W) (w/2)) :
    Upper (cut hA (z-w) * correction (clip hA z w) W * cut hA (z-w)) w := by
  intro x
  rw [form_sandwich (cut_sa hA _), correction_form]
  have hi := upper_of_norm (inverse_bound ((clip_sa hA z w).sub hW) (half_pos hw) hb)
    (cut hA (z-w) x)
  have h := mul_le_mul_of_nonneg_left hi (sq_nonneg w)
  rw [← mul_assoc,show w^2 * (w/2)⁻¹ = 2*w by field_simp] at h
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (cut_contract hA (z-w) x) 2) hw.le
  linarith

theorem schur_exception (hW : IsSelfAdjoint W) (hw : 0 < w)
    (hb : Lower (clip hA z w - W) (w/2)) :
    countAbove (A+W) (z+w) ≤ countAbove A z := by
  refine (schur_count hA hW hw hb hw.le).trans (countAbove_mono ?_)
  intro x hx
  rw [form_add] at hx
  linarith [schur_upper hA hW hw hb x]

end
end FixedCayley
