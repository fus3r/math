import Positioning.PulseForward

namespace Pulse
open Strip Finset Real
noncomputable section

variable {n : ℕ}

def fourierTail (f : Word n → Bool) (d : ℕ) : ℝ :=
  ∑ S ∈ (univ : Finset (Finset (Fin n))).filter (fun S => d ≤ S.card), coeff f S ^ 2

theorem markov_tail (f : Word n → Bool) {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    (d:ℝ)^k * fourierTail f d ≤
    (104976*k/log k)^k * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) := by
  refine le_trans ?_ (forward_moment hk n f)
  unfold fourierTail
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S : Finset (Fin n) => d ≤ S.card) univ)
    (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro S h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr (mem_filter.mp h).2) _) (sq_nonneg _)

theorem tail_of_order (f : Word n → Bool) {s d k : ℕ} (hk : 2 ≤ k)
    (hd : 0 < d) (hs : ∀ x, sens f x ≤ s)
    (h : 104976 * (k:ℝ)/log k * s ≤ (d:ℝ)/2) :
    fourierTail f d ≤ (2:ℝ)⁻¹ ^ k := by
  have hl := log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hm : (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ≤ (s:ℝ)^k := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := sum_le_card_nsmul (univ : Finset (Word n)) (fun x => (sens f x : ℝ)^k)
      ((s:ℝ)^k) (fun x _ => pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hs x)) k)
    rw [card_univ, word_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at H
    exact H
  apply (mul_le_mul_iff_right₀ (pow_pos (show (0:ℝ) < d by positivity) k)).mp
  refine (markov_tail f hk d).trans ((mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (104976*k/log k)^k by positivity)).trans ?_)
  rw [← mul_pow, ← mul_pow, ← div_eq_mul_inv]
  exact pow_le_pow_left₀ (by positivity) h _

theorem log_four_lb {m : ℝ} (hm : 4 ≤ m) : 1 ≤ log m := by
  apply (le_log_iff_exp_le (by linarith)).mpr
  have he : exp (1/2) ≤ 2 := by
    have h := Real.exp_bound_div_one_sub_of_interval (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)
    norm_num at h
    exact h
  calc
    exp 1 = exp (1/2) * exp (1/2) := by rw [← exp_add]; norm_num
    _ ≤ 2 * 2 := mul_le_mul he he (exp_pos _).le (by norm_num)
    _ ≤ _ := by norm_num; exact hm

/-- Uniform superexponential Fourier tail in units of maximum sensitivity. -/
theorem fourier_decay (f : Word n → Bool) {s d : ℕ} (hd : 0 < d)
    (hs : ∀ x, sens f x ≤ s) {m : ℝ} (hm : 4 ≤ m)
    (hdm : 419904 * m * s ≤ (d:ℝ)) :
    fourierTail f d ≤ exp (-(m * log m * log 2)) := by
  let k := ⌈m * log m⌉₊
  have hmp : (0:ℝ) < m := by linarith
  have hl := log_four_lb hm
  have he : m ≤ m * log m := le_mul_of_one_le_right hmp.le hl
  have hc : m * log m ≤ (k:ℝ) := Nat.le_ceil _
  have hx : m ≤ (k:ℝ) := he.trans hc
  have hk : 2 ≤ k := by exact_mod_cast (show (2:ℝ) ≤ k by linarith)
  have hlk : log m ≤ log k := log_le_log hmp hx
  have hkl : 0 < log k := by linarith
  have hb : (k:ℝ) ≤ 2*m*log k := by
    have h' : (k:ℝ) < m * log m + 1 := Nat.ceil_lt_add_one (by linarith)
    have h'' := mul_le_mul_of_nonneg_left hlk hmp.le
    linarith
  have hz : 104976 * (k:ℝ) / log k ≤ 209952 * m := by
    rw [div_le_iff₀ hkl]
    linarith
  have hstep : 104976 * (k:ℝ)/log k * s ≤ (d:ℝ)/2 := by
    have h := mul_le_mul_of_nonneg_right hz (show (0:ℝ) ≤ s by positivity)
    linarith
  refine (tail_of_order f hk hd hs hstep).trans ?_
  rw [inv_pow, ← Real.exp_log (pow_pos (show (0:ℝ) < 2 by norm_num) k), log_pow,
    ← exp_neg, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hc (log_nonneg (by norm_num))

end
end Pulse
