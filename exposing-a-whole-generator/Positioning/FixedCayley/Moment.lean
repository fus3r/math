import Positioning.FixedCayley.MomentTime
import Positioning.FixedCayley.Test

/-! Initial control of a whole family of ranks from the short-word
trace test. This applies to both the scalar and the perturbed path. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {n k j : ℕ} {t : Draw n} {X Y : FieldOp n} {F : TreeOp} {b z : ℝ}

def Manageable (k : ℕ) (X : FieldOp n) (F : TreeOp) :=
  Expansion (k^4) (exp ((k:ℝ)^4)) X F

theorem moment_count (hk : 8 ≤ k) (hm : MomentTime k t.1 j) (ht : ShortAt k t)
    (h : Manageable k X F) (i : Index t.1) (ha : IsSelfAdjoint (X t i))
    (hf : ‖F‖ ≤ b) (hb : 1 ≤ b) (hb' : b ≤ 10) :
    fractionAbove X (b+startWidth k/2) t i ≤ decay t.1 ((k:ℝ)^(-14:ℝ)) := by
  let m := 2*j
  let r := exp (-(1/(k:ℝ)^4))
  let s := b+startWidth k/2
  have hp : 0 < s := by unfold s; linarith [startWidth_pos (k := k) (by omega)]
  have he := (h.pow m).trace ht hm.length i
  rw [Pi.pow_apply,Pi.pow_apply] at he
  have hu := (abs_le.mp (he.trans hm.error)).2
  have hh : (tr (X t i ^ m)).re / (block t.1 i).dim ≤ 2*b^m := by
    have hh := (tree_pow_le F m).trans (pow_le_pow_left₀ (norm_nonneg _) hf _)
    linarith [one_le_pow₀ (n := m) hb]
  have hc : fractionAbove X s t i * s^m ≤ 2*b^m := by
    unfold fractionAbove
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (count_moment ha hp.le j) (Nat.cast_nonneg _)).trans hh
  refine le_trans ?_ hm.gain
  change fractionAbove X s t i ≤ 2*r^m
  apply le_of_mul_le_mul_right _ (pow_pos hp m)
  apply hc.trans
  rw [mul_assoc,← mul_pow,mul_comm r]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (moment_ratio hk hb hb') _) (by norm_num)

theorem moment_seed (hk : 8 ≤ k) (ht : ∀ᶠ t in draws n, ShortAt k t)
    (h : Manageable k X F) (ha : ∀ t i, IsSelfAdjoint (X t i))
    (hf : ‖F‖ ≤ b) (hb : 1 ≤ b) (hb' : b ≤ 10)
    (hy : ∀ᶠ t in draws n, ∀ i, Upper (Y t i-X t i) (z-b+startWidth k/2)) :
    ∀ᶠ t in draws n, ∀ i, fractionAbove Y (z+startWidth k) t i ≤
      decay t.1 ((k:ℝ)^(-14:ℝ)) := by
  have he : ∀ᶠ t in draws n, ∃ j, MomentTime k t.1 j := hp_prime (Ω := fun p => Sample p n) (P := fun p => ∃ j, MomentTime k p j) (moment_time hk)
  filter_upwards [ht,hy,he] with t ht' hu hj i
  obtain ⟨j,hj⟩ := hj
  apply le_trans _ (moment_count hk hj ht' h i (ha t i) hf hb hb')
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply countAbove_mono
  intro x hx
  have hv := hu i x
  rw [form_sub] at hv
  linarith

theorem Manageable.seed (hk : 8 ≤ k) (ht : ∀ᶠ t in draws n, ShortAt k t)
    (h : Manageable k X F) (ha : ∀ t i, IsSelfAdjoint (X t i))
    (hf : ‖F‖ ≤ b) (hb : 1 ≤ b) (hb' : b ≤ 10) :
    ∀ᶠ t in draws n, ∀ i, fractionAbove X (b+startWidth k) t i ≤
      decay t.1 ((k:ℝ)^(-14:ℝ)) := by
  apply moment_seed hk ht h ha hf hb hb'
  apply Eventually.of_forall
  intro t i
  rw [sub_self,sub_self,zero_add]
  exact upper_of_norm (by rw [norm_zero]; exact (half_pos (startWidth_pos (by omega))).le)

end
end FixedCayley
