import Positioning.PulseUniform
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

namespace Pulse
open Strip Finset Filter Topology
noncomputable section

variable {n L k : ℕ}

theorem pulse_desc_scaled (m : ℕ) (hL : k ≤ L) :
    ((L:ℝ) - k)^k * (m:ℝ)^k ≤ ((m*L).descFactorial k:ℝ) := by
  have he : (L-k)*m ≤ m*L+1-k := by
    by_cases hm : m = 0
    · simp [hm]
    rw [Nat.sub_mul, Nat.mul_comm L m]
    have hk : k ≤ k*m := by
      nth_rw 1 [← Nat.mul_one k]
      exact Nat.mul_le_mul_left k (by omega)
    omega
  have h := (Nat.pow_le_pow_left he k).trans (Nat.pow_sub_le_descFactorial (m*L) k)
  have hc : ((((L-k)*m)^k:ℕ):ℝ) ≤ ((m*L).descFactorial k:ℝ) := by exact_mod_cast h
  simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hL, mul_pow] using hc

theorem pulse_desc_lift (f : Word n → Bool) (hL : 0 < L) (hk : k ≤ L) :
    ((L:ℝ)-k)^k * (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) ≤
    (∑ T : Finset (Fin (n*L)), coeff (f ∘ packParity n L) T ^ 2 *
        (T.card.descFactorial k:ℝ)) := by
  let G (T : Finset (Fin (n*L))) := coeff (f ∘ packParity n L) T ^ 2 *
      (T.card.descFactorial k:ℝ)
  let A := (univ : Finset (Finset (Fin n))).image (pBlocks L)
  calc
    _ ≤ ∑ T ∈ A, G T := by
      unfold A
      rw [Finset.sum_image (pBlocks_injective hL).injOn, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      unfold G
      rw [packParity_coeff hL, pBlocks_card, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (pulse_desc_scaled _ hk) (sq_nonneg _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
        (fun _ _ _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))

theorem raw_moment (hk : 0 < k) {C : ℝ}
    (h : ∀ (n : ℕ) (f : Word n → Bool),
      (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k : ℝ)) ≤
        C * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n))
    (n : ℕ) (f : Word n → Bool) :
    (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) ≤
        C * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) := by
  let A := ∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k
  let B := C * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n)
  have he : Tendsto (fun L : ℕ => (1 - (k:ℝ)/L)^k * A) atTop (𝓝 A) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (k:ℝ))).pow k
    simpa using hh.mul_const A
  change A ≤ B
  apply le_of_tendsto he
  filter_upwards [eventually_ge_atTop k] with L hL
  have hp := hk.trans_le hL
  have hreal : (0:ℝ) < L := by exact_mod_cast hp
  have hh := (pulse_desc_lift f hp hL).trans (h (n*L) (f ∘ packParity n L))
  rw [packParity_mean hp, mul_left_comm C] at hh
  change ((L:ℝ)-k)^k * A ≤ (L:ℝ)^k * B at hh
  rw [show (1-(k:ℝ)/L) = ((L:ℝ)-k)/L by field_simp, div_pow, div_mul_eq_mul_div]
  exact (div_le_iff₀ (pow_pos hreal k)).mpr (by rwa [mul_comm B])

end
end Pulse

