import Positioning.FixedCayley.Tree
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Ring.Units

/-! Quadratic-form bounds and the real spectrum on a Hilbert space,
including the infinite free model. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Ring
open scoped InnerProductSpace NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Op E} {s z w : ℝ}

theorem Lower.unit (h : Lower A s) (hs : 0 < s) : IsUnit A := by
  apply ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A
    (c := ⟨s,hs.le⟩) (show (0:ℝ) < s from hs)
  intro x
  rw [mul_comm]
  exact (h x).trans (RCLike.re_le_norm _)

theorem Upper.spectrum_le (h : Upper A s) {x : ℝ} (hx : x ∈ spectrum ℝ A) : x ≤ s := by
  by_contra! hxs
  have hn := spectrum.mem_iff.mp hx
  rw [Algebra.algebraMap_eq_smul_one] at hn
  exact hn ((gap_lower h x).unit (sub_pos.mpr hxs))

theorem Lower.inv_norm (h : Lower A s) (hs : 0 < s) : ‖inverse A‖ ≤ s⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hh := h (inverse A x)
  rw [form_pair,unit_apply_inverse (h.unit hs)] at hh
  by_cases hx : inverse A x = 0
  · rw [hx,norm_zero]; positivity
  rw [← div_eq_inv_mul,le_div_iff₀ hs]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  linarith [hh.trans (pair_le x (inverse A x))]

theorem Lower.inv_nonneg (h : Lower A s) (hs : 0 < s) : Lower (inverse A) 0 := by
  intro x
  have hh := h.mono hs.le (inverse A x)
  rw [form_pair,unit_apply_inverse (h.unit hs),pair_comm,zero_mul] at hh
  rw [zero_mul]; exact hh

theorem norm_of_forms (hA : IsSelfAdjoint A) (hs : 0 ≤ s)
    (h : Upper A s) (l : Lower A (-s)) : ‖A‖ ≤ s := by
  rw [A.norm_eq_iSup_rayleighQuotient hA.isSymmetric]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa [hx,ContinuousLinearMap.rayleighQuotient] using hs
  change |form A x / ‖x‖^2| ≤ s
  rw [abs_div,abs_of_pos (pow_pos (norm_pos_iff.mpr hx) _),
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr hx) _)]
  exact abs_le.mpr ⟨by rw [← neg_mul]; exact l x,h x⟩

theorem adj_pair (h : IsSelfAdjoint A) (x y : E) : pair (A x) y = pair x (A y) :=
  congrArg RCLike.re (h.isSymmetric x y)

theorem adj_flip (h : IsSelfAdjoint A) (x y : E) : pair (A x) y = pair (A y) x :=
  (adj_pair h x y).trans (pair_comm _ _)

theorem adj_gap (h : IsSelfAdjoint A) (z : ℝ) : IsSelfAdjoint (gap z A) :=
  ((IsSelfAdjoint.all z).smul (IsSelfAdjoint.one _)).sub h

theorem adj_inv (h : IsSelfAdjoint A) : IsSelfAdjoint (inverse A) := by
  rw [isSelfAdjoint_iff,← inverse_star,h.star_eq]

theorem adj_compare (h : IsSelfAdjoint A) (ha : Lower A s) (hs : 0 < s) (x y : E) :
    2 * pair y x ≤ form A x + form (inverse A) y := by
  have hh := ha.mono hs.le (inverse A y-x)
  simp only [form_pair,map_sub,pair_sub_left,pair_sub_right,zero_mul] at hh
  rw [adj_flip h x,unit_apply_inverse (ha.unit hs)] at hh
  rw [form_pair,form_pair,pair_comm (inverse A y)]
  linarith

theorem mean_nonneg {A : TreeOp} (h : Lower A s) (hs : 0 < s) :
    0 ≤ mean (inverse A) := by
  simpa only [zero_mul,mean] using h.inv_nonneg hs root

theorem mean_le_one {A : TreeOp} (h : Lower A s) (hs : 0 < s)
    (hr : ∀ x : Tree, (pair x root)^2 ≤ form A x) : mean (inverse A) ≤ 1 := by
  have he := hr (inverse A root)
  rw [form_pair,unit_apply_inverse (h.unit hs),pair_comm root] at he
  rw [mean,form_pair]
  nlinarith

end
end FixedCayley
