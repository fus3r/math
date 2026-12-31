import Positioning.Expansion.Bound

/-! Relative displacement for the additive column, with no bound
on the size of the field or the dimension of a block. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {X : Bool → Mat N (ZMod p)} (U : Abelian (Column I N p) G)
    (π : Unitary G E) (x : E) {d : ℝ}

theorem relative (hc : Fintype.card I = 47) (hp : 4 < p) (hg : Generates X)
    (hd : 0 ≤ d) (he : ∀ i, ‖π (U.map (Pi.single i 1)) x - x‖ ≤ d)
    (h : ∀ j a s, ∃ g : G,
      (∀ v, g * U.map v = U.map (modify j (Frames.coeff X a) s v) * g) ∧
      ‖π g x - x‖ ≤ 188*d) (v : Column I N p) : ‖π (U.map v) x - x‖ ≤ 2000*d := by
  let w : Freq I N p → ℝ := U.mass π x
  have hw (ℓ) : 0 ≤ w ℓ := sq_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),U.displacement π p]
  refine (active_bound w hw v).trans (away_bound w hw hc hp hg d ?_ ?_)
  · intro i
    change (∑ ℓ : Freq I N p, gap (ℓ (Pi.single i 1))^2 * U.mass π x ℓ) ≤ _
    rw [← U.displacement]
    exact pow_le_pow_left₀ (norm_nonneg _) (he i) 2
  intro j a s
  obtain ⟨g,ha,hb⟩ := h j a s
  exact (U.transport π (Win X j) g _ ha x).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (by norm_num)))

end
end Multiplicity.Expansion

