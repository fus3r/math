import Positioning.FixedCayley.Separation
import Positioning.FixedCayley.Iterations

/-! Simultaneous short-word separation and the unconditional initial
trace test used by the moment argument. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {p : Prime} {k n : ℕ}

theorem length_nonneg (k : ℕ) (p : Prime) : 0 ≤ shortLength k p :=
  div_nonneg (log_nonneg (size_gt_one p).le) (by positivity)

theorem code_growth (hk : 4 ≤ k) (hn : n ≤ 2*k) (p : Prime) :
    (n*2+1:ℝ)^⌊shortLength k p⌋₊ ≤ size p^(1/2:ℝ) := by
  have hp := size_pos p
  have hl := log_nonneg (size_gt_one p).le
  have hn' : (n:ℝ) ≤ 2*k := by exact_mod_cast hn
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hm : log (n*2+1:ℝ) ≤ (k:ℝ)^3/2 := by
    have hh : (8:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    linarith [log_le_sub_one_of_pos (by positivity : 0 < (n*2+1:ℝ)),
      mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg k)]
  rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_rpow hp]
  refine (mul_le_mul (Nat.floor_le (length_nonneg k p)) hm
    (log_nonneg (by simp)) (length_nonneg _ _)).trans ?_
  rw [shortLength]
  have hkp : 0 < (k:ℝ) := by linarith
  exact le_of_eq (by field_simp)

theorem length_small (hk : 4 ≤ k) :
    ∀ᶠ p in growingPrimes, shortLength k p ≤ size p^(1/4:ℝ) := by
  have h := log_cost (by norm_num : (0:ℝ) < 1/4) 1
  filter_upwards [(tendsto_comap (f := fun p : Prime => (p:ℕ))).eventually h] with p hp
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hl := log_nonneg (size_gt_one p).le
  exact (div_le_self hl (one_le_pow₀ (n := 3) h₁)).trans (by simpa only [one_mul] using hp)

theorem separated_hp (hk : 4 ≤ k) (hn : n ≤ 2*k) :
    ∀ᶠ t in draws n, Separated t.2 (shortLength k t.1) := by
  apply hp_of_cost (a := 1/4) (C := n*2+2^n*((n*2:ℝ)^2+1)) (by norm_num)
  filter_upwards [length_small hk] with p hl
  have hp := size_pos p
  have hu : 1/size p ≤ size p ^ (-(1/4:ℝ)) := by
    have h := decay_anti p (by norm_num : (1/4:ℝ) ≤ 1)
    rwa [decay,rpow_neg hp.le,rpow_one,← one_div] at h
  have hh : (n*2+1:ℝ)^⌊shortLength k p⌋₊ * (shortLength k p/size p) ≤
      size p ^ (-(1/4:ℝ)) := by
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right (mul_le_mul (code_growth hk hn p) hl
      (length_nonneg k p) (by positivity)) hp.le).trans_eq ?_
    rw [← rpow_add hp,div_eq_mul_inv,← rpow_neg_one,← rpow_add hp];norm_num
  refine (separation_bound p n (length_nonneg k p)).trans ?_
  rw [add_mul,mul_assoc (2^n:ℝ),add_mul ((n*2:ℝ)^2),one_mul]
  have ha := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (n*2:ℝ))
  rw [show (n:ℝ)*(2/size p) = (n*2:ℝ)*(1/size p) by ring]
  exact add_le_add ha (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hu (sq_nonneg _)) hh) (by positivity))

theorem short : Short := by
  filter_upwards [eventually_ge_atTop 4] with k hk n hn
  exact short_of_separated (separated_hp hk hn)

theorem separated_fixed (n : ℕ) (L : ℝ) :
    ∀ᶠ t in draws n, Separated t.2 L := by
  let k := n+4
  have he : ∀ᶠ p in growingPrimes, L ≤ shortLength k p := by
    filter_upwards [(tendsto_log_atTop.comp grow).eventually
      (eventually_ge_atTop (L*(k:ℝ)^3))] with p hp
    have hk : 0 < k := by unfold k;omega
    exact (le_div_iff₀ (by positivity)).mpr hp
  have hh := hp_prime (Ω := fun p => Sample p n) (P := fun p => L ≤ shortLength k p) he
  filter_upwards [separated_hp (show 4 ≤ k by unfold k;omega) (show n ≤ 2*k by unfold k;omega),
    hh] with t ht hu w hw hn hl
  exact ht w hw hn (hl.trans hu)

end
end FixedCayley
