import Positioning.FixedCayley.Cost

/-! Plugging a single polynomial approximation into the comparison.
The high-probability form inequalities can involve the incoming variable.
Only the conditional cost uses the old history. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ} {a : Weights} {c x z z' w ℓ : ℝ}

def fractionAbove (X : FieldOp n) (z : ℝ) : Cost Index n :=
  fun t i => (countAbove (X t i) z : ℝ) / (block t.1 i).dim

def Transfer (X : FieldOp n) (Y : FieldOp (n+1)) (z z' w ℓ c : ℝ) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (Z : Cost Index (n+1)),
    (∀ᶠ t in draws (n+1), ∀ i,
      fractionAbove Y (z'+ℓ) t i ≤ fractionAbove X z (past t) i + Z t i ∧
      fractionAbove Y (z'+w) t i ≤ fractionAbove X z (past t) i) ∧
    ∀ᶠ t in draws n, ∀ i,
      Weighted t.1 C c (fractionAbove X (z-w) t i) (fun y => Z (extend t y) i)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem compare_shift {A W Y : Op E} (h : Upper (Y - (A+W)) (z'-z)) (r : ℝ) :
    countAbove Y (z'+r) ≤ countAbove (A+W) (z+r) := by
  apply countAbove_mono
  intro u hu
  have he := h u
  rw [form_sub] at he
  linarith

theorem single_transfer {A W Y B : Op E} (hA : IsSelfAdjoint A)
    (hw : 0 < w) (hl : 0 < ℓ) (hW : IsSelfAdjoint W)
    (h : Upper (Y - (A+W)) (z'-z)) (hb : Lower (clip hA z w - W) (w/2))
    (he : Upper (correction (clip hA z w) W - B) (ℓ/2))
    (d : ℕ) :
    (countAbove Y (z'+ℓ) : ℝ) / d ≤ (countAbove A z : ℝ) / d +
      hs2 (cut hA (z-w) * B * cut hA (z-w)) / d / (ℓ/2)^2 ∧
    (countAbove Y (z'+w) : ℝ) / d ≤ (countAbove A z : ℝ) / d := by
  constructor
  · rw [div_right_comm _ (d : ℝ) ((ℓ/2)^2), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact (Nat.cast_le.mpr (compare_shift h ℓ)).trans (schur_ordinary hA hW hw hb hl he)
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr ((compare_shift h w).trans (schur_exception hA hW hw hb))) (Nat.cast_nonneg _)

variable {X : FieldOp n} {Y W B : FieldOp (n+1)}

def clipped (hX : ∀ t i, IsSelfAdjoint (X t i)) (z w : ℝ) : FieldOp n :=
  fun t i => clip (hX t i) z w

def corr (D W : FieldOp n) : FieldOp n := fun t i => correction (D t i) (W t i)

theorem transfer_of_test (hX : ∀ t i, IsSelfAdjoint (X t i))
    (hw : 0 < w) (hl : 0 < ℓ) (hc : Controlled B c)
    (h : ∀ᶠ t in draws (n+1), ∀ i, IsSelfAdjoint (W t i) ∧
      Upper (Y t i - (prior X t i + W t i)) (z'-z) ∧
      Lower (prior (clipped hX z w) t i - W t i) (w/2) ∧
      Upper (corr (prior (clipped hX z w)) W t i - B t i) (ℓ/2)) :
    Transfer X Y z z' w ℓ c := by
  obtain ⟨C,hC,hc'⟩ := hc.on_cut hX (z-w) ℓ
  let P : FieldOp n := fun t i => cut (hX t i) (z-w)
  refine ⟨C,hC,fun t i => rawCost P B t i / (ℓ/2)^2,?_,hc'⟩
  filter_upwards [h] with t ht i
  obtain ⟨hW,hu,hb,he⟩ := ht i
  exact single_transfer (A := prior X t i) (hX (past t) i) hw hl hW hu hb he (block t.1 i).dim

theorem transfer_walk
    (h : Transfer (pathOp a n) (pathOp a (n+1)) (wall a n + x) (wall a (n+1) + x) w ℓ c) :
    Move a n x w ℓ c := by
  obtain ⟨C,hC,Z,ht,hw⟩ := h
  refine ⟨C,hC,Z,?_,?_⟩
  · simp only [fractionAbove,add_assoc] at ht
    exact ht
  · simp only [fractionAbove, add_sub_assoc] at hw
    exact hw

end
end FixedCayley
