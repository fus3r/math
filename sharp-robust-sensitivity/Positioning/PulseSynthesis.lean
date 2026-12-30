import Positioning.PulseProduct
import Positioning.PulseParity

namespace Pulse
open Strip Finset Real
noncomputable section

theorem factorial_of_walks {n k : ℕ} (hk : 2 ≤ k) (f : Word n → Bool)
    (bounds : ∀ (x : Word n) (j : Batch),
     (∑ U ∈ layer n k, ∑ z ∈ parts U, item f x (2*k) j z ^ 2) ≤
       (k.factorial : ℝ) * (2*k/log k)^k * (sens f x:ℝ)^k) :
    (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k : ℝ)) ≤
      (104976*k/log k)^k * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) := by
  have hl := Real.log_pos (show (1:ℝ) < k by exact_mod_cast (show 1 < k by omega))
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  apply (mul_le_mul_iff_right₀ hf).mp
  refine (moment_sq f k (rooted f) (fun U _ S h => rooted_eq f U S h)).trans ?_
  have hi (x : Word n) :
      (∑ U ∈ layer n k, rooted f U x ^ 2) ≤
      (k.factorial:ℝ) * ((104976*k/log k)^k * (sens f x:ℝ)^k) := by
    refine (root_bound f x k _ (by positivity) (fun j _ => bounds x j)).trans_eq ?_
    rw [show (104976:ℝ)*k/log k = 52488 * (2*k/log k) by ring, mul_pow 52488]
    ring
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sum (_ : Finset (Word n)) _ (_ : ℝ),
    mul_sum (_ : Finset (Word n)) _ (_ : ℝ)]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => hi x)) (by positivity)

end
end Pulse
