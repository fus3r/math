import Positioning.PulseSynthesis
import Positioning.PulseBounds

/-! Dimension-free forward moment bounds for every Boolean function.
The numerical constant here allows all possible split indices. -/
namespace Pulse
open Strip Finset Real
noncomputable section

theorem factorial_moment {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (f : Word n → Bool) :
    (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card.descFactorial k : ℝ)) ≤
      (104976*k/log k)^k * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) := by
  apply factorial_of_walks hk f
  intro x j
  exact item_estimate f x hk j (fun A => first_half f A x) (fun A => second_half f A x)

theorem forward_moment {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (f : Word n → Bool) :
    (∑ S : Finset (Fin n), coeff f S ^ 2 * (S.card : ℝ)^k) ≤
      (104976*k/log k)^k * ((∑ x : Word n, (sens f x : ℝ)^k) / (2:ℝ)^n) :=
  raw_moment (by omega) (factorial_moment hk) n f

end
end Pulse
