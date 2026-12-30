import Positioning.PulseLowTail

namespace Pulse.Lower
open Strip Finset Real
noncomputable section

variable {k m : ℕ}

theorem order_choice (hk : 6 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ k / log (k:ℝ) ≤ 2*m ∧ (6*(m:ℝ))^(2*m) ≤ exp 4 ^ k := by
  let m := ⌊(k:ℝ) / log k⌋₊
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have hl := log_four_lb (m := (k:ℝ)) (by linarith)
  have hl' : 0 < log k := by linarith
  have hx : 1 ≤ (k:ℝ) / log k := by
    rw [le_div_iff₀ hl']
    linarith [log_le_sub_one_of_pos hp]
  have hm : 0 < m := Nat.floor_pos.mpr hx
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmk : (m:ℝ) * log k ≤ k :=
    (le_div_iff₀ hl').mp (Nat.floor_le (by positivity))
  have hmk' : (m:ℝ) ≤ k := (le_mul_of_one_le_right (by positivity) hl).trans hmk
  have hcost : 6*(m:ℝ) ≤ (k:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul hk' hmk' (by positivity) hp.le
  have he := log_le_log (by positivity) hcost
  rw [log_pow] at he
  push_cast at he
  have hnum := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ m by positivity)
  have hh : (k:ℝ)/log k < (m:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨m,hm,by linarith,?_⟩
  rw [← exp_nat_mul,← exp_log (pow_pos (show 0 < 6*(m:ℝ) by positivity) (2*m)),
    exp_le_exp,log_pow]
  push_cast
  linarith

theorem square_weight {f : Word (m*m) → Bool} (k : ℕ) :
    coeff f univ ^ 2 * ((m:ℝ)*m)^k ≤
      ∑ S : Finset (Fin (m*m)), coeff f S ^ 2 * (S.card:ℝ)^k := by
  have h := single_le_sum (f := fun S : Finset (Fin (m*m)) => coeff f S ^ 2 * (S.card:ℝ)^k)
    (fun _ _ => by positivity) (mem_univ univ)
  simpa only [card_univ,Fintype.card_fin,Nat.cast_mul] using h

theorem raw_example (hk : 6 ≤ k) :
    ∃ (m : ℕ) (f : Word (m*m) → Bool), 0 < m ∧ (∀ x, sens f x ≤ m) ∧
      (k / (2 * exp 4 * log k))^k * (m:ℝ)^k <
      ∑ S : Finset (Fin (m*m)), coeff f S ^ 2 * (S.card:ℝ)^k := by
  obtain ⟨m,hm,hsize,hcost⟩ := order_choice hk
  obtain ⟨f,hs,hf⟩ := square_lower m hm
  have hl : 0 < log k := log_pos (by exact_mod_cast (show 1 < k by omega))
  have hc : (1:ℝ) / exp 4 ^ k < coeff f univ ^ 2 := by
    refine lt_of_lt_of_le ?_ hf
    calc
      _ ≤ 1 / (6*(m:ℝ))^(2*m) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hcost
      _ < _ := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)
  refine ⟨m,f,hm,hs,?_⟩
  refine lt_of_lt_of_le ?_ (square_weight k)
  calc
    _ ≤ ((m:ℝ) / exp 4)^k * (m:ℝ)^k := by
      have hh : k / (2 * exp 4 * log k) ≤ (m:ℝ) / exp 4 := by
        rw [show (k / (2 * exp 4 * log k)) = ((k:ℝ) / log k / 2) / exp 4 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh _) (by positivity)
    _ = (1:ℝ) / exp 4 ^ k * ((m:ℝ)*m)^k := by rw [div_pow,mul_pow]; ring
    _ < _ := mul_lt_mul_of_pos_right hc (by positivity)

end
end Pulse.Lower
