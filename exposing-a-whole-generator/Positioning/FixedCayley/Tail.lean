import Positioning.FixedCayley.AuxReady

/-! The length-k geometric truncation fits both requirements for the
moment argument, coefficient mass and approximation accuracy. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k : ℕ}

def TailBound (k : ℕ) :=
  (1 - (displacement k)^2/16)^k * auxCap k ≤ startWidth k/16

theorem tail_bound : ∀ᶠ k in atTop, TailBound k := by
  filter_upwards [eventual_subscale,mag_escape (16*24*16^4)
    (by norm_num : (81/10000:ℝ) < (1+(-1/250)*2)*4+(-2))] with k h he
  let a := (displacement k)^2/16
  have ha : 0 ≤ a := by unfold a;positivity
  have hc : 0 ≤ auxCap k := (mag_pos h.two _).le
  have hb : 0 ≤ 1-a := by
    unfold a
    nlinarith [h.pos,h.small]
  have hr : 1-a ≤ exp (-a) := by linarith [add_one_le_exp (-a)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hr k) hc).trans ?_
  rw [← exp_nat_mul,mul_neg,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_div_factorial_le_exp ((k:ℝ)*a) (by positivity) 4)
    (div_nonneg (startWidth_pos h.two).le (by norm_num)))
  have ht : (k:ℝ)*a = mag k (1+(-1/250)*2)/16 := by
    simp only [a,displacement,mag_pow,Nat.cast_ofNat,← mul_div_assoc]
    rw [← mag_mul h.two,mag_one]
  rw [ht,div_pow,mag_pow,Nat.cast_ofNat]
  change mag k _ ≤ _ * (mag k (-2)/16)
  rw [← mag_mul h.two] at he
  norm_num [Nat.factorial]
  linarith

theorem aux_mass (hk : 64 ≤ k) :
    (k:ℝ) + (2 + 2*(1+(k:ℝ))^k*2) + 4 ≤ exp ((k:ℝ)^4) := by
  have hk' : (64:ℝ) ≤ k := by exact_mod_cast hk
  have he : (1+(k:ℝ))^k ≤ exp ((k:ℝ)^2) := by
    rw [pow_two,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (k:ℝ)]) _
  have hf : 1 ≤ exp ((k:ℝ)^2) := one_le_exp (sq_nonneg _)
  calc
    _ ≤ (k+10:ℝ)*exp ((k:ℝ)^2) := by
      linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ (k:ℝ)+6 by positivity)]
    _ ≤ exp ((k:ℝ)+9) * exp ((k:ℝ)^2) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp ((k:ℝ)+9)]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      have h₂ : (k:ℝ)+9 ≤ (k:ℝ)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ (k:ℝ)^2 by linarith) (sq_nonneg (k:ℝ))]

end
end FixedCayley
