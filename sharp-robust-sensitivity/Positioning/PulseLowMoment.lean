import Positioning.PulseLowOrder

namespace Pulse
open Strip Finset Real
noncomputable section

/-- A matching lower bound even for falling factorials and maximum sensitivity. -/
theorem factorial_lower {k : ℕ} (hk : 6 ≤ k) :
    ∃ (n s : ℕ) (f : Word n → Bool), 0 < s ∧ (∀ x, sens f x ≤ s) ∧
      (k / (4 * exp 4 * log k))^k * (s:ℝ)^k <
      ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k:ℝ) := by
  obtain ⟨m,f,hm,hs,hh⟩ := Lower.raw_example hk
  let L := 2*k
  have hp : k < L := by unfold L; omega
  have hL : 0 < L := by omega
  have hl : 0 < (L:ℝ)-k := sub_pos.mpr (Nat.cast_lt.mpr hp)
  refine ⟨m*m*L,m*L,f ∘ packParity (m*m) L,Nat.mul_pos hm hL,?_,?_⟩
  · intro x
    rw [packParity_sens]
    exact Nat.mul_le_mul_right L (hs _)
  · refine lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_left hh (pow_pos hl k)).trans_le
      (pulse_desc_lift f hL hp.le))
    rw [← mul_pow,← mul_pow,← mul_pow]
    congr 1
    unfold L
    push_cast
    ring

/-- For every order k ≥ 6, one function witnesses the lower bound for both
moments with a strictly positive denominator. -/
theorem moment_lower {k : ℕ} (hk : 6 ≤ k) :
    ∃ (n : ℕ) (f : Word n → Bool),
      0 < (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ∧
      (k / (4 * exp 4 * log k))^k * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) <
        (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k:ℝ)) ∧
      (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k:ℝ)) ≤
        (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card:ℝ)^k) := by
  obtain ⟨n,s,f,hp,hs,h⟩ := factorial_lower hk
  have hl : 0 < log k := log_pos (by exact_mod_cast (show 1 < k by omega))
  have hm : (∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n ≤ (s:ℝ)^k := by
    apply (div_le_iff₀ (by positivity)).mpr
    have H := sum_le_card_nsmul (univ : Finset (Word n)) (fun x => (sens f x : ℝ)^k)
      ((s:ℝ)^k) (fun x _ => pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (hs x)) k)
    simpa only [card_univ, word_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm ((s:ℝ)^k)] using H
  refine ⟨n,f,?_,lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm (by positivity)) h,?_⟩
  · by_contra! hz
    have he := factorial_moment (show 2 ≤ k by omega) n f
    have hn := he.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)
    exact (not_lt_of_ge (by positivity)) (h.trans_le hn)
  · refine sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact_mod_cast Nat.descFactorial_le_pow S.card k

end
end Pulse
