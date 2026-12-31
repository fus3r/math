import Positioning.Transfer.Vanishing
import Positioning.Alphabet.AlphabetGraph

/-!
Theorem 1 and the proper-colouring corollary of `multiplicity.tex`.
The two graphs can be taken on the same vertex set. The first is a
connected Cayley graph. The second keeps a subgraph with a proper
edge-colouring. The proof includes the regular comparison estimate.
-/
namespace Multiplicity.DHY
open Words.Construction MultiplicityAudit
open scoped Classical

/-- For each repetition threshold and each positive density target,
the chromatic number in both conclusions can be arbitrarily large. -/
theorem both {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    CayleyGoal M k η ∧ ProperGoal M k η :=
  both_goals hM hk hη (Transfer.vanishing M)

theorem cayley (M k : ℕ) (hM : 0 < M) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    CayleyGoal M k η := (both hM hk hη).1

theorem proper (M k : ℕ) (hM : 0 < M) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ProperGoal M k η := (both hM hk hη).2

/-- The same conclusions with only distinct-spectrum inputs as generators,
including the simultaneous choice of the subgroup and its subgraph. -/
theorem paper_labels {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {η : ℝ} (hη : 0 < η) :
    ∃ (n p : ℕ) (_ : Fact p.Prime), 0 < n ∧ 6 ∣ n ∧ n ≤ p ∧ 2*M < p ∧
      AlphabetCut.OnPaperLabels M n p k η :=
  AlphabetCut.witnesses hM hk hη (Transfer.vanishing M)

end Multiplicity.DHY

