import Positioning.Multiplicity.Damping

/-! Quantifier order for the path argument. The number of mixing steps
depends on the path length and the desired error, before the slot count. -/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Filter Real

theorem power_threshold {r σ ε : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (hε : 0 ≤ ε) (he : ε ≤ r^2/2) :
    ∃ m : ℕ, ∀ᶠ q : ℕ in atTop,
      √(1/(q:ℝ) + 1/q) + ε^(2*(2^m : ℕ)) ≤ (r^(2^m : ℕ)*σ)^4 := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < σ^4/2 by positivity)
    (show (1/4:ℝ) < 1 by norm_num)
  let a := 2^m
  let d := (r^a*σ)^4 / 2
  have hd : 0 < d := by unfold d; positivity
  have hp : ε^(2*a) ≤ d := by
    have hm' : (1/4:ℝ)^a ≤ σ^4/2 := (pow_le_pow_of_le_one (by norm_num)
      (by norm_num : (1/4:ℝ) ≤ 1) (Nat.lt_two_pow_self (n := m)).le).trans hm.le
    rw [pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg ε)
      ((pow_le_pow_left₀ hε he 2).trans (show (r^2/2)^2 ≤ r^4*(1/4) by linarith)) a).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (r^4)^a)).trans ?_
    unfold d
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm 4 a]
    exact le_of_eq (mul_div_assoc _ _ _).symm
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(d^2/2))
  refine ⟨m, (eventually_ge_atTop N).mono fun q hq => ?_⟩
  have hq' := hN.trans_le (Nat.cast_le.mpr hq)
  have hu : 1/(q:ℝ) ≤ d^2/2 :=
    (one_div_le ((by positivity : 0 < 1/(d^2/2)).trans hq') (by positivity)).mpr hq'.le
  have hs : √(1/(q:ℝ) + 1/q) ≤ d := sqrt_le_iff.mpr ⟨hd.le,by linarith⟩
  exact (add_le_add hs hp).trans (by unfold d a; linarith)

theorem overhead_choice (I : Type*) [Fintype I] [DecidableEq I] {k : ℕ} (hk : 0 < k)
    {t : ℝ} (ht : 0 < t) :
    ∃ σ : ℝ, 0 < σ ∧ 8^k * Channel.overhead I k σ ≤ t := by
  let a := (8:ℝ)^k * Fintype.card (Path (Finset I) k) * k
  have ha : 0 < a := by
    have := Fintype.card_pos (α := Path (Finset I) k)
    unfold a; positivity
  refine ⟨t/a,by positivity,?_⟩
  unfold Channel.overhead
  rw [← mul_assoc,← mul_assoc]
  exact (mul_div_cancel₀ t ha.ne').le

end
end Multiplicity

