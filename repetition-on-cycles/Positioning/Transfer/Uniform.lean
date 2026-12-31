import Positioning.Transfer.Bound
import Positioning.Expansion.Six
import Positioning.Alphabet.AlphabetTargets

/-! The two successive limits of the comparison theorem in
`multiplicity.tex`, over all sufficiently large multiples of six.
The prime threshold can depend on the rank. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

open Filter MultiplicityAudit

theorem uniform_regular (M : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℕ, ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime], Bound M n p δ := by
  have hb : Even (Fintype.card (Fin 6)) := by rw [Fintype.card_fin]; decide
  obtain ⟨r,c,hc,h⟩ := Selection.comparison (2*M) hb
    (Expansion.Six.expands (Fintype.card_fin 6)) (show 0 < δ/2 by positivity)
  refine ⟨6*(r+1),?_⟩
  rintro _ ht ⟨t,rfl⟩
  have : NeZero t := NeZero.of_pos (by omega)
  let n := 6*t
  let e : (Fin 6 × Fin t) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [n])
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

theorem all_blocks (M : ℕ) : AllBlocks.UniformComparison M := by
  intro δ hd
  obtain ⟨r,hr⟩ := uniform_regular M hd
  refine ⟨r,fun n hn h6 => ?_⟩
  obtain ⟨P,hP⟩ := hr n hn h6
  exact ⟨P,fun p hp _ => (AllBlocks.bound_iff_every M n p δ).mp (hP p hp)⟩

/-- All finite-dimensional complex unitary blocks, with the original
distinct-spectrum alphabet, in the order of quantifiers of the paper. -/
theorem comparison (M : ℕ) : AlphabetCut.UniformKept M :=
  (AlphabetCut.uniform_iff M).mp (all_blocks M)

end
end Multiplicity.Transfer

