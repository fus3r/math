import Positioning.FixedCayley.Quasirandom
import Positioning.FixedCayley.Character
import Positioning.FixedCayley.Centralizer
import Positioning.FixedCayley.Short

/-! The only input to the short-word test still needed here is
simultaneous nonvanishing of the upper right entries. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {p : Prime} {n k : ℕ}

theorem eventually_prime_ge (m : ℕ) : ∀ᶠ p : Prime in growingPrimes, m ≤ (p:ℕ) :=
  (tendsto_comap (f := fun p : Prime => (p:ℕ))).eventually (eventually_ge_atTop m)

theorem char_scale : ∀ᶠ p in growingPrimes,
    2 * size p ≤ (decay p (1/8) * (size p/4))^2 := by
  filter_upwards [absorb_prime 32 (by norm_num : (1:ℝ) < -(1/8+1/8)+2)] with p hp
  rw [rpow_one,rpow_add (size_pos p),rpow_two,← decay,decay_add] at hp
  linarith

theorem char_estimate : ∀ᶠ p in growingPrimes, ∀ (g : SL p), g 0 1 ≠ 0 → ∀ (W : Block (SL p)),
    |(tr (op W.rep g)).re / W.dim| ≤ decay p (1/8) := by
  filter_upwards [eventually_prime_ge 4,char_scale] with p hp hs g hg W
  have hh : ‖tr (op W.rep g)‖^2 ≤ 2*size p := by
    have he := W.char_bound g (centralizer_card hg)
    rw [Nat.cast_mul,Nat.cast_ofNat] at he
    exact he
  have hd : 0 < (W.dim:ℝ) := Nat.cast_pos.mpr W.dim_pos
  have hl : size p/4 ≤ (W.dim:ℝ) := by
    have he : size p ≤ 4 * (W.dim:ℝ) := quasi_dim hp W.rep W.nontrivial
    linarith
  have hc := decay_pos p (1/8)
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  refine (Complex.abs_re_le_norm _).trans ?_
  have h₀ := size_pos p
  exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hh.trans hs)).trans
    (mul_le_mul_of_nonneg_left hl hc.le)

def Separated (g : Sample p n) (L : ℝ) :=
  ∀ w : Word, Uses n w → w ≠ 1 → (w.toWord.length:ℝ) ≤ L → evaluate g w 0 1 ≠ 0

theorem short_of_separated
    (h : ∀ᶠ t in draws n, Separated t.2 (shortLength k t.1)) :
    ∀ᶠ t in draws n, ShortAt k t := by
  have hc := hp_prime (Ω := fun p => Sample p n)
    (P := fun p => ∀ (g : SL p), g 0 1 ≠ 0 → ∀ (W : Block (SL p)),
      |(tr (op W.rep g)).re / W.dim| ≤ decay p (1/8)) char_estimate
  filter_upwards [h,hc] with t ht he w hu hw hl i
  exact he _ (ht w hu hw hl) (block _ i)

end
end FixedCayley
