import Positioning.Transfer.Bound
import Positioning.Expansion.Expands
import Positioning.Words.Deduction

/-! Regular comparison at every sufficiently large rank divisible
by 48, with the prime threshold allowed to depend on that rank. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

open Filter

theorem finite_limit (M : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℕ, ∀ t ≥ r, ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], Bound M (48*t) p δ := by
  have hb : Even (Fintype.card (Fin 48)) := by rw [Fintype.card_fin]; decide
  obtain ⟨r,c,hc,h⟩ := Selection.comparison (2*M) hb
    (Expansion.expands (Fintype.card_fin 48)) (show 0 < δ/2 by positivity)
  refine ⟨r+1,fun t ht => ?_⟩
  have : NeZero t := NeZero.of_pos (by omega)
  let n := 48*t
  let e : (Fin 48 × Fin t) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [n])
  have hl := Differences.failure_limit (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
    (testDegree n)
  have he : 0 < min c (1/2) := by positivity
  apply eventually_atTop.mp
  filter_upwards [h (Fin t) (by rw [Fintype.card_fin]; omega),hl.eventually_lt_const he,
    eventually_gt_atTop 2,eventually_ge_atTop n] with p hp h0 hp' hn
  intro _
  have hh : Draw.miss (accepts e p) < min c (1/2) := by
    rw [miss_accepts e hp']
    exact (miss_valid hn).trans_lt h0
  obtain ⟨a⟩ := alphabet_nonempty n p hn
  obtain ⟨hc',ht'⟩ := lt_min_iff.mp hh
  exact to_bound e a hp' ht' (hp (population e a M) hc')

theorem vanishing (M : ℕ) : Vanishing M := by
  intro δ hd
  obtain ⟨r,hr⟩ := finite_limit M hd
  exact ⟨48*(r+1),by positivity,dvd_mul_of_dvd_left (by decide : 6 ∣ 48) _,hr _ (Nat.le_succ r)⟩

end
end Multiplicity.Transfer

