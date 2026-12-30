import Positioning.FixedCayley.Peak

/-! Mixing for a centered correlation under a word law. Its weighted
mean costs the square root of the ratio estimate. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {p : Prime} {k : SL p → ℂ} {Y : SL p → Op E} {C : ℝ} {f : SL p → SL p}

namespace GramLaw

variable (h : GramLaw Y k) (hp : PeakScale p) (hC : 0 ≤ C) (hf : Spread (ratioMap f) C)
include h hp hC hf

theorem peak_probability :
    fraction (fun t => ratioMap f t ∈ peak k) ≤ 2*C*decay p (1/8) := by
  refine (hf _ _ (h.peak_small hp)).trans ?_
  rw [mul_div_assoc,mul_comm 2,mul_assoc]
  exact mul_le_mul_of_nonneg_left (box_budget p) hC

theorem ratio_mean : avg (fun t => |(k (ratioMap f t)).re|) ≤
    (k 1).re * ((2*C+1) * decay p (1/8)) := by
  let P := fun t => ratioMap f t ∈ peak k
  have he : fraction P + decay p (1/8) ≤ (2*C+1) * decay p (1/8) := by
    rw [add_mul,one_mul];exact add_le_add_left (h.peak_probability hp hC hf) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he h.nonneg)
  rw [fraction_avg,← avg_const (X := SL p × SL p) (decay p (1/8)),← avg_add,← avg_mul]
  apply avg_mono
  intro t
  by_cases ht : P t
  · rw [ind_of_true ht,mul_add,mul_one]
    exact (h.uniform _).trans (le_add_of_nonneg_right (mul_nonneg h.nonneg (decay_pos _ _).le))
  · rw [ind_of_false ht,zero_add]
    exact le_of_not_gt fun hh => ht (mem_filter.mpr ⟨mem_univ _,hh⟩)

theorem weighted_corr (P : SL p → Prop) :
    avg (fun y => ind (P y) * (k (f y)).re) ≤ (2*C+1)*decay p (1/16)*(k 1).re := by
  have he := (h.corr_avg P f).trans (mul_le_mul_of_nonneg_left (h.ratio_mean hp hC hf) h.nonneg)
  have hc : 1 ≤ 2*C+1 := by linarith
  have hd := decay_pos p (1/16)
  have hg := h.nonneg
  apply (le_abs_self _).trans
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  refine he.trans ?_
  rw [show (1/8:ℝ) = 1/16+1/16 by norm_num,decay_add]
  have hi : 2*C+1 ≤ (2*C+1)^2 := le_self_pow₀ hc (by decide)
  linarith [mul_le_mul_of_nonneg_right hi
    (by positivity : 0 ≤ (decay p (1/16))^2*(k 1).re^2)]
end GramLaw

end
end FixedCayley
