import Positioning.FixedCayley.Short

/-! A logarithmic moment, chosen after k has been fixed. The same
choice works for degree k⁴ and coefficient mass up to exp(k⁴). -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k j : ℕ} {p : Prime} {b : ℝ}

def startWidth (k : ℕ) := (k:ℝ)^(-2:ℝ)

theorem neg_nat_power (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    x^(-(m:ℝ)) = 1/x^m := by rw [Real.rpow_neg hx,Real.rpow_natCast,one_div]

theorem startWidth_eq (k : ℕ) : startWidth k = 1/(k:ℝ)^2 := by
  simpa only [startWidth,Nat.cast_ofNat] using neg_nat_power (k:ℝ) (Nat.cast_nonneg _) 2

theorem startWidth_pos (hk : 2 ≤ k) : 0 < startWidth k := by
  have hh : 0 < (k:ℝ) := by linarith [cast_two hk]
  rw [startWidth_eq]; positivity

theorem moment_ratio (hk : 8 ≤ k) (hb : 1 ≤ b) (hb' : b ≤ 10) :
    b ≤ (b+startWidth k/2) * exp (-(1/(k:ℝ)^4)) := by
  have hh : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have h₁ : startWidth k ≤ 1 := by rw [startWidth_eq,div_le_iff₀ (by positivity)]; nlinarith
  have h₂ : (b+startWidth k/2) * (1/(k:ℝ)^4) ≤ startWidth k/2 := by
    have h₀ : b+startWidth k/2 ≤ (k:ℝ)^2/2 := by nlinarith
    refine (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 1/(k:ℝ)^4)).trans ?_
    rw [startWidth_eq]; exact le_of_eq (by field_simp)
  have he : 0 ≤ b+startWidth k/2 := by linarith [startWidth_pos (k := k) (by omega)]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/(k:ℝ)^4))) he]

structure MomentTime (k : ℕ) (p : Prime) (j : ℕ) : Prop where
  length : ((k^4*(2*j):ℕ):ℝ) ≤ shortLength k p
  error : (exp ((k:ℝ)^4))^(2*j) * decay p (1/8) ≤ 1
  gain : 2*(exp (-(1/(k:ℝ)^4)))^(2*j) ≤ decay p ((k:ℝ)^(-14:ℝ))

theorem moment_time (hk : 8 ≤ k) : ∀ᶠ p in growingPrimes, ∃ j, MomentTime k p j := by
  have hh : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hs : (k:ℝ)^(-14:ℝ) < 1/(k:ℝ)^12 := by
    rw [show (k:ℝ)^(-14:ℝ) = 1/(k:ℝ)^14 by
      simpa only [Nat.cast_ofNat] using neg_nat_power (k:ℝ) hp.le 14]
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by linarith) (by decide))
  filter_upwards [(tendsto_log_atTop.comp grow).eventually
    (eventually_ge_atTop (2*(k:ℝ)^8)),decay_absorb 2 hs] with p hlog hab
  let L := log (size p)
  change 2*(k:ℝ)^8 ≤ L at hlog
  have hl : 0 ≤ L := log_nonneg (size_gt_one p).le
  let j := ⌊L/(k:ℝ)^8⌋₊
  have hj : (j:ℝ) ≤ L/(k:ℝ)^8 := Nat.floor_le (by positivity)
  have hj' : L/(k:ℝ)^8 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have ht : 2 ≤ L/(k:ℝ)^8 := (le_div_iff₀ (by positivity)).mpr hlog
  have ht' : L/(k:ℝ)^8 ≤ ((2*j:ℕ):ℝ) := by push_cast; linarith
  have hd : ((k^4*(2*j):ℕ):ℝ) ≤ L/(k:ℝ)^3 := by
    push_cast
    calc
      _ ≤ (k:ℝ)^4*(2*(L/(k:ℝ)^8)) := by gcongr
      _ = L/(k:ℝ)^3*(2/(k:ℝ)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  refine ⟨j,hd,?_,?_⟩
  · have hc : L/(k:ℝ)^3 ≤ L/8 :=
      div_le_div_of_nonneg_left hl (by norm_num)
        (by exact le_trans hh (le_self_pow₀ (by linarith) (by decide : 3 ≠ 0)))
    rw [← exp_nat_mul,decay,rpow_def_of_pos (size_pos p),← exp_add,exp_le_one_iff]
    change ((2*j:ℕ):ℝ)*(k:ℝ)^4 + L * -(1/8) ≤ 0
    rw [Nat.cast_mul,Nat.cast_pow] at hd
    linarith
  · apply le_trans _ hab
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [← exp_nat_mul,decay,rpow_def_of_pos (size_pos p),exp_le_exp]
    change _ ≤ L * _
    apply (mul_le_mul_of_nonpos_right ht' (by simp [hp.le] : -(1/(k:ℝ)^4) ≤ 0)).trans
    exact le_of_eq (by field_simp)

end
end FixedCayley
