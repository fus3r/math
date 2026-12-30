import Positioning.FixedCayley.Correlation
import Positioning.FixedCayley.ShortTrace

/-! The subset on which a normalized correlation is large fits
in the polynomial interpolation budget. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {p : Prime} {k : SL p → ℂ} {Y : SL p → Op E}

def boxSize (p : Prime) := ⌊size p^(7/8:ℝ)⌋₊

def PeakScale (p : Prime) : Prop :=
  4 ≤ (p:ℕ) ∧ 16 * size p ^ 3 <
    size p * (((boxSize p:ℝ)+1)^3 * (decay p (1/8))^2)

theorem peak_scale : ∀ᶠ p in growingPrimes, PeakScale p := by
  filter_upwards [eventually_prime_ge 4,absorb_prime 16
    (by norm_num : (3:ℝ) < 1+(7/8*3 + (-(1/8))*2))] with p hp he
  refine ⟨hp,?_⟩
  have hh := size_pos p
  rw [rpow_add hh,rpow_one,rpow_add hh,show (3:ℝ) = ↑(3:ℕ) by norm_num,
    show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast,rpow_mul_natCast hh.le,
    rpow_mul_natCast hh.le] at he
  unfold decay
  exact he.trans_lt (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) (by positivity) (by decide)) (by positivity)) hh)

theorem box_budget (p : Prime) : ((boxSize p:ℝ)+1)/size p ≤ 2 * decay p (1/8) := by
  have hp := size_pos p
  have ha := Nat.floor_le (show 0 ≤ size p^(7/8:ℝ) by positivity)
  have he : 1 ≤ size p^(7/8:ℝ) := one_le_rpow (size_gt_one p).le (by norm_num)
  rw [div_le_iff₀ hp,decay,mul_assoc,← rpow_add_one hp.ne',
    show (-(1/8:ℝ))+1 = 7/8 by norm_num]
  unfold boxSize;linarith

def peak (k : SL p → ℂ) :=
  univ.filter (fun g => (k 1).re * decay p (1/8) < |(k g).re|)

theorem GramLaw.peak_sum (h : GramLaw Y k) (hp : PeakScale p) :
    size p * ((peak k).card * ((k 1).re * decay p (1/8))^2) ≤
      16*size p^3 * (k 1).re^2 := by
  have he := kernel_second hp.1 h.mean_zero h.adj h.lower
  refine le_trans ?_ (he.trans ?_)
  · apply mul_le_mul_of_nonneg_left _ (size_pos p).le
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (peak k)) (fun _ _ _ => sq_nonneg _))
    apply sum_le_sum
    intro g hg
    exact pow_le_pow_left₀ (mul_nonneg h.nonneg (decay_pos _ _).le)
      ((mem_filter.mp hg).2.le.trans (Complex.abs_re_le_norm _)) _
  · exact mul_le_mul_of_nonneg_right (by linarith [sl_upper_real p]) (sq_nonneg _)

theorem GramLaw.peak_small (h : GramLaw Y k) (hp : PeakScale p) :
    (peak k).card < (boxSize p+1)^3 := by
  have hs := size_pos p
  have hd := decay_pos p (1/8)
  rcases h.nonneg.eq_or_lt with hz|hz
  · have hh : peak k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro g hg
      have hh := (mem_filter.mp hg).2
      rw [← hz,zero_mul] at hh
      exact hh.not_ge ((h.uniform g).trans hz.ge)
    rw [hh,card_empty]; positivity
  have ha : size p * ((peak k).card * ((k 1).re * decay p (1/8))^2) <
      size p * (((boxSize p:ℝ)+1)^3 * (decay p (1/8))^2) * (k 1).re^2 :=
    (h.peak_sum hp).trans_lt (mul_lt_mul_of_pos_right hp.2 (by positivity))
  have hh : ((peak k).card:ℝ) < ((boxSize p:ℝ)+1)^3 := by
    field_simp at ha
    exact ha
  exact_mod_cast hh

end
end FixedCayley
