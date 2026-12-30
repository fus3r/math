import Positioning.FixedCayley.Reduction
import Positioning.FixedCayley.Mixing

/-!
# Fixed-degree random Cayley graphs of SL₂ over the prime fields

Theorem 1 of the accompanying paper, with the displayed constant in
`fixed_two`. The constants precede the choice of k. Both signs and
every nontrivial irreducible representation are controlled on the same
tuple. The generators are independent uniform draws, with multiplicity.
-/

namespace FixedCayley
open FixedAudit Filter Topology
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ

/-- The full statement, with the quantifiers in the audited definition. -/
theorem fixed : FixedAudit.Target :=
  fixed_of_words short mixing (by norm_num)

/-- The equivalent counting formulation using either-sign outliers. -/
theorem fixed_counting : FixedAudit.CountingTarget :=
  FixedAudit.target_iff.mp fixed

/-- The regular action on the orthogonal complement of the constants. -/
theorem fixed_regular : FixedAudit.RegularTarget :=
  FixedAudit.target_iff_regular.mp fixed

/-- The argument also permits the explicit absolute constant C = 2.
Here we keep the constant visible throughout the final edge conversion. -/
theorem fixed_two : ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    Tendsto (success 2 k) growingPrimes (𝓝 1) := by
  have hc : (0:ℝ) < 1/16 := by norm_num
  have hm := sharp_moves short mixing hc (curve_bound short mixing hc)
  have he : ∀ᶠ k : ℕ in atTop, 2 ≤ k ∧ ∀ u : ℝ, |u| = light k → OneSide k u := by
    filter_upwards [eventually_ge_atTop 2,short.initial,hm,width_budget,
      budgets (by norm_num : (0:ℝ) < 1/16000) (by norm_num : (0:ℝ) < 14) hc
        (by norm_num : (0:ℝ) < 4)] with k hk hs ht hw hb
    refine ⟨hk,fun u hu => ?_⟩
    obtain ⟨U⟩ := hb
    have hg := (path_empty hu).gain hk (width_ge_seed hk) hc U (hs u hu) (ht u hu)
      (Nat.zero_le k) (by omega)
    rw [total,mul_comm,hw] at hg
    filter_upwards [hg] with t hh
    apply (signed_iff_tests _ _ _).mpr
    intro i
    have ha := hh i
    rw [H,walk_const,wall_const hk hu] at ha
    exact ha
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp he
  refine ⟨k₀,(h₀ k₀ le_rfl).1,fun k hk => ?_⟩
  obtain ⟨h₂,h⟩ := h₀ k hk
  have ha := h _ (abs_of_pos (light_pos h₂))
  have hb := h (-light k) (by rw [abs_neg,abs_of_pos (light_pos h₂)])
  exact (hp_iff (Ω := fun p => Sample p k) (P := fun t => Good t.2 (edge 2 k))).mp
    ((ha.and hb).mono fun _ ht => both_edges h₂ ht.1 ht.2)

end FixedCayley
