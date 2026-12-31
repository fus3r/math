import Positioning.Transfer.Population

/-! The finite population inequality implies the regular comparison,
losing only the reciprocal probability of an admissible input. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

variable (e : N ≃ Fin n) (a : Alphabet n p)

theorem form_eq (hp : 2 < p) (f : GroupSpace M n p → ℝ) :
    ⟪(population e a M).op (vec f),vec f⟫ =
      fraction n p * (Fintype.card (GroupSpace M n p) * 𝔼 i, score M f i) := by
  rw [positive_eq,mul_expect,← label_mean e a hp]
  apply expect_congr rfl
  intro v _
  rw [Selection.Population.F]
  by_cases hv : accepts e p v.2
  · rw [ite_eq_left (show (population e a M).valid v.2 from hv),part_eq e a hp f v hv,
      ite_eq_left hv]
  rw [ite_eq_right (show ¬(population e a M).valid v.2 from hv),inner_zero_left,ite_eq_right hv]

theorem to_bound (hp : 2 < p) {δ : ℝ}
    (hmiss : Draw.miss (accepts e p) < 1 / 2)
    (h : ∀ x, |⟪(population e a M).op x,x⟫| ≤ (δ / 2)*‖x‖^2) :
    Bound M n p δ := by
  rw [miss_accepts e hp] at hmiss
  have ht : 1/2 ≤ fraction n p := by rw [fraction_eq a]; linarith
  intro f
  change |𝔼 i, score M f i| ≤ δ * Cayley.pair f f
  have he := h (vec f)
  rw [form_eq e a hp,norm_sq,abs_mul,abs_mul,
    abs_of_nonneg (by linarith : 0 ≤ fraction n p),abs_of_nonneg (Nat.cast_nonneg _)] at he
  let c := (Fintype.card (GroupSpace M n p) : ℝ)
  let r := |𝔼 i, score M f i|
  have h0 : 0 < c := by unfold c; positivity
  have hr : 0 ≤ r := abs_nonneg _
  have hh : fraction n p * (c*r) ≤ δ / 2 * (c * Cayley.pair f f) := he
  apply le_of_mul_le_mul_left _ h0
  linarith [mul_le_mul_of_nonneg_right ht (mul_nonneg h0.le hr)]

end
end Multiplicity.Transfer

