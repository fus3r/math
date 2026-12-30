import Positioning.PulseReverseODE

namespace Pulse.Rev
open Finset
noncomputable section

def rem (r : ℕ) (t : ℝ) : ℝ :=
  t + 2 * ∑ j ∈ range r,
    c r (j+1) / jSq j * (1 - Real.exp (-jSq j * t))

@[simp] theorem rem_zero (r : ℕ) : rem r 0 = 0 := by simp [rem]

theorem rem_deriv (r : ℕ) (t : ℝ) : HasDerivAt (rem r) (E r t) t := by
  have hh (j : ℕ) (_ : j ∈ range r) :
      HasDerivAt (fun t => c r (j+1) / jSq j * (1 - Real.exp (-jSq j * t)))
        (wave r j t) t := by
    have hp : 0 < jSq j := by unfold jSq; positivity
    convert ((((hasDerivAt_id' t).const_mul (-jSq j)).exp).const_sub 1).const_mul
      (c r (j+1) / jSq j) using 1
    unfold wave
    field_simp
  exact (hasDerivAt_id' t).fun_add ((HasDerivAt.fun_sum hh).const_mul 2)

theorem rem_nonneg (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rem r t := by
  simpa only [rem_zero] using at_zero_le (rem_deriv r) (fun _ hx => (E_range r hx).1) ht

theorem rem_small (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : rem r t ≤ t := by
  have hd (x : ℝ) := (hasDerivAt_id' x).fun_sub (rem_deriv r x)
  have he := at_zero_le hd (fun _ hx => sub_nonneg.mpr (E_range r hx).2) ht
  simpa [sub_nonneg] using he

theorem rem_power (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    rem r t ≤ t * ((r:ℝ) * t)^r := by
  have hd (x : ℝ) :=
    ((hasDerivAt_pow (r+1) x).const_mul (r.factorial:ℝ)).fun_sub (rem_deriv r x)
  have he := at_zero_le hd (fun x hx => by
    apply sub_nonneg.mpr
    apply (E_bound r hx).trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    exact le_mul_of_one_le_left (pow_nonneg hx _) (by simp)) ht
  have h1 : rem r t ≤ (r.factorial:ℝ)* t^(r+1) := by simpa [sub_nonneg] using he
  have h2 : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  calc
    _ ≤ _ := h1
    _ ≤ (r:ℝ)^r * t^(r+1) := mul_le_mul_of_nonneg_right h2 (pow_nonneg ht _)
    _ = _ := by rw [pow_succ, mul_pow]; ring

def eps (r : ℕ) (a b : ℝ) := rem r (a*b) / a

theorem eps_nonneg (r : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ eps r a b := div_nonneg (rem_nonneg _ (mul_nonneg ha.le hb)) ha.le

theorem eps_le (r : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    eps r a b ≤ b := by
  unfold eps
  exact (div_le_iff₀ ha).mpr ((rem_small _ (mul_nonneg ha.le hb)).trans_eq (mul_comm _ _))

theorem eps_power (r : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    eps r a b ≤ b * ((r:ℝ)*a*b)^r := by
  unfold eps
  apply (div_le_iff₀ ha).mpr
  apply (rem_power r (mul_nonneg ha.le hb)).trans_eq
  ring

end
end Pulse.Rev

