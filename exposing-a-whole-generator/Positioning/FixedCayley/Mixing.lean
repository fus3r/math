import Positioning.FixedCayley.Projection
import Positioning.FixedCayley.GramMixing
import Positioning.FixedCayley.WordSpread

/-! Conditional weighted compression for one fresh argument. A
single ratio of two independently sampled evaluations suffices. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {p : Prime} {C : ℝ} {f : SL p → SL p}

namespace Block
variable (W : Block (SL p)) {P : Op W.E}

theorem centered_avg (h : IsStarProjection P) (f : SL p → SL p) (A : SL p → Prop) :
    avg (fun y => ind (A y) * (hs2 (P * W.action (f y) * P) / W.dim)) =
      (W.density P)^2 * fraction A +
      avg (fun y => ind (A y) * (W.kernel (W.centered P) (f y)).re) / W.dim := by
  rw [fraction_avg,← avg_mul]
  have he (y : SL p) :
      ind (A y) * (hs2 (P * W.action (f y) * P) / W.dim) =
        W.density P ^ 2 * ind (A y) +
          (ind (A y) * (W.kernel (W.centered P) (f y)).re) / W.dim := by
    rw [W.kernel_cost h,density];ring
  simp_rw [he,avg_add]
  congr 1
  unfold avg
  rw [← sum_div,div_right_comm]

theorem weighted (h : IsStarProjection P) (hp : PeakScale p) (hC : 0 ≤ C)
    (hf : Spread (ratioMap f) C) :
    Weighted p (2*C+1) (1/16) (W.density P)
      (fun y => hs2 (P * W.action (f y) * P) / W.dim) := by
  intro A
  have he := (W.gram (W.centered_tr h)).weighted_corr hp hC hf A
  have hh := he.trans (mul_le_mul_of_nonneg_left (W.centered_le h)
    (mul_nonneg (by positivity) (decay_pos _ _).le))
  rw [W.centered_avg h, mul_add]
  apply add_le_add
  · exact le_mul_of_one_le_left (mul_nonneg (sq_nonneg _) (fraction_nonneg _)) (by linarith)
  · rw [← mul_assoc,density,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (Nat.cast_nonneg _)
end Block

theorem mixing : Mixing (1/16) := by
  intro n w hw P hP
  let C := 40*(w.toWord.length:ℝ)+16
  have hc : 0 ≤ C := by unfold C;positivity
  refine ⟨2*C+1,by positivity,?_⟩
  have he := hp_prime (Ω := fun p => Sample p n) (P := PeakScale) peak_scale
  filter_upwards [he,word_spread hw] with t hp hf i
  exact (block t.1 i).weighted (hP t i) hp hc hf

end
end FixedCayley
