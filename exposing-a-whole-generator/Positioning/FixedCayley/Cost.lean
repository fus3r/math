import Positioning.FixedCayley.Field

/-! Conditional compression estimates are stable under finite linear
combinations. Constants may depend on the deterministic polynomial. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem hs2_add (A B : Op E) : hs2 (A+B) ≤ 2 * (hs2 A + hs2 B) := by
  let e := stdOrthonormalBasis ℂ E
  rw [hs2_basis _ e,hs2_basis A e,hs2_basis B e, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro i _
  rw [add_apply]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖A (e i)‖ - ‖B (e i)‖)]

theorem hs2_smul (x : ℝ) (A : Op E) : hs2 (x • A) = x^2 * hs2 A := by
  let e := stdOrthonormalBasis ℂ E
  simp only [hs2_basis _ e, smul_apply, norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_sum]

theorem Weighted.le {p : Prime} {C c m : ℝ} {Z W : SL p → ℝ} (h : Weighted p C c m W)
    (hz : ∀ y, Z y ≤ W y) : Weighted p C c m Z :=
  fun P => (avg_mono fun y => mul_le_mul_of_nonneg_left (hz y)
    (ind_nonneg (P y))).trans (h P)

variable {n : ℕ} {B W : FieldOp (n+1)} {c : ℝ}

theorem costAt_add (P : FieldOp n) (B W : FieldOp (n+1)) (t : Draw n) (i : Index t.1)
    (y : SL t.1) :
    costAt P (B+W) t i y ≤ 2 * (costAt P B t i y + costAt P W t i y) := by
  rw [← rawCost_extend, ← rawCost_extend, ← rawCost_extend]
  suffices hh : ∀ s : Draw (n+1), ∀ j, rawCost P (B+W) s j ≤
      2 * (rawCost P B s j + rawCost P W s j) from hh (extend t y) i
  intro s j
  unfold rawCost
  rw [Pi.add_apply,Pi.add_apply,mul_add,add_mul,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hs2_add _ _) (Nat.cast_nonneg _)

theorem costAt_smul (P : FieldOp n) (B : FieldOp (n+1)) (t : Draw n) (i : Index t.1)
    (x : ℝ) (y : SL t.1) :
    costAt P (x • B) t i y = x^2 * costAt P B t i y := by
  rw [← rawCost_extend, ← rawCost_extend]
  suffices hh : ∀ s : Draw (n+1), ∀ j, rawCost P (x • B) s j = x^2 * rawCost P B s j from
    hh (extend t y) i
  intro s j
  unfold rawCost
  rw [Pi.smul_apply,Pi.smul_apply,mul_smul_comm,smul_mul_assoc,hs2_smul,mul_div_assoc]

theorem Controlled.add (h : Controlled B c) (hw : Controlled W c) : Controlled (B+W) c := by
  intro P hp
  obtain ⟨C,hC,hb⟩ := h P hp
  obtain ⟨D,hD,hu⟩ := hw P hp
  refine ⟨2*(C+D),by positivity,?_⟩
  filter_upwards [hb,hu] with t ht hs i
  exact (((ht i).add (hs i)).scale (show (0:ℝ) ≤ 2 by norm_num)).le (costAt_add _ _ _ _ _)

theorem Controlled.smul (h : Controlled B c) (x : ℝ) : Controlled (x • B) c := by
  intro P hp
  obtain ⟨C,hC,hb⟩ := h P hp
  refine ⟨x^2*C,by positivity,?_⟩
  filter_upwards [hb] with t ht i
  exact ((ht i).scale (sq_nonneg x)).le fun y => (costAt_smul _ _ _ _ _ y).le

theorem controlled_zero (n : ℕ) (c : ℝ) : Controlled (0 : FieldOp (n+1)) c := by
  intro P _
  refine ⟨0,le_rfl,Eventually.of_forall fun t i Q => ?_⟩
  have he (y : SL t.1) : costAt P 0 t i y = 0 := by
    change hs2 (P t i * 0 * P t i) / _ = 0
    simp [hs2]
  simp only [he, mul_zero, avg_const, zero_mul,le_refl]

end
end FixedCayley
