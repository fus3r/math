import Positioning.Expansion.Power
import Positioning.Expansion.Generic
import Positioning.Selection.Comparison

/-! Block words of length independent of the rank and the prime.
This supplies the last expansion hypothesis of finite selection. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Selection Filter Layers
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime]

def repeated (B : Type) (k : ℕ) : Path (Frames.Step B × Bool) k → Word B :=
  displacement (slow FreeGroup.of)

theorem repeated_eval (k : ℕ) (X : MatPair N p) :
    words (repeated B k) X = displacement (slow (Frames.block X)) (n := k) := by
  funext a
  rw [words,repeated,map_displacement]
  have he : FreeGroup.lift (Frames.block (B := B) X) ∘ slow FreeGroup.of =
      slow (Frames.block X) := by
    funext ⟨j,b⟩
    cases b <;> simp [slow]
  rw [he]

def scale (B : Type) [Fintype B] : ℝ := 9552000^2 * Fintype.card (Frames.Step B)

omit [DecidableEq B] in
theorem scale_one [Nonempty B] : 1 ≤ scale B := by
  have ht : 1 ≤ (Fintype.card (Frames.Step B) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold scale
  linarith

theorem repeated_good [Nonempty B] [Nonempty N] (hb : Fintype.card B = 48)
    (hp : 4 < p) (hn : Fintype.card N < p) {X : MatPair N p} (hg : Generates X)
    {k : ℕ} {ε : ℝ} (hk : (ratio (scale B))^k ≤ ε) :
    Good (repeated B k) ε X := by
  have hu : Uniform (Frames.block (B := B) X) 9552000 :=
    fun f _ hd he => whole _ _ hb hp hn hg hd he
  rw [Good,repeated_eval]
  exact power (hu.slow scale_one) (Real.sqrt_nonneg _) k hk

theorem expands (hb : Fintype.card B = 48) : Selection.Expands B := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (ratio_lt (scale_one (B := B)))
  refine ⟨_,inferInstance,inferInstance,repeated B k,?_⟩
  intro N _ _ _ η hη
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := N)).ne'
  let e := Fintype.equivFinOfCardEq hn
  have hl := Differences.failure_limit (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
    ((2*n+1)*Fintype.card (N × N))
  filter_upwards [eventually_gt_atTop 4,eventually_gt_atTop (Fintype.card N),
    hl.eventually_lt_const hη] with p hp hN ht
  intro _
  refine lt_of_le_of_lt ?_ ((generic (p := p) e).trans_lt ht)
  apply expect_le_expect
  intro X _
  by_cases hx : Generates X
  · rw [flag_false (not_not.mpr hx),flag_false (not_not.mpr (repeated_good hb hp hN hx hk.le))]
  rw [flag_true hx]
  unfold flag; split <;> norm_num

end
end Multiplicity.Expansion

