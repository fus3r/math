import Positioning.Words.Graph
import Mathlib.Data.Nat.Prime.Infinite

/-!
Quantifiers of the comparison-to-graph deduction. Only regular
representations are needed here. A single suitable rank for each
tolerance suffices, then the prime may be arbitrarily large.
-/
namespace Multiplicity.Words.Construction
noncomputable section

def Vanishing (M : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧ 6 ∣ n ∧ ∃ P : ℕ,
    ∀ p ≥ P, ∀ [Fact p.Prime], Bound M n p δ

def Examples (M k : ℕ) (η : ℝ) : Prop :=
  ∃ (n p : ℕ) (_ : Fact p.Prime), 0 < n ∧ 6 ∣ n ∧ n ≤ p ∧ 2*M < p ∧ Both M n p k η

theorem deduction {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (h : Vanishing M) : Examples M k η := by
  let t := (min η (k:ℝ)⁻¹ ^ 2 / 64)^3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨n,hn,hs,P,hP⟩ := h (t/2) (by positivity)
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (P+n+2*M+1)
  have := Fact.mk hp'
  have := NeZero.of_pos hn
  exact ⟨n,p,‹Fact p.Prime›,hn,hs,by omega,by omega,
    both M n p hM (by omega) (by omega) (by positivity : 0 ≤ t/2) hη hk
      (half_lt_self ht) (hP p (by omega))⟩

end
end Multiplicity.Words.Construction

