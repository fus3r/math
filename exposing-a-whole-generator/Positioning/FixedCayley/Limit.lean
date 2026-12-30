import Positioning.FixedCayley.WalkRank

/-! Specialization to the empty initial word list. Both inputs are at
fixed k before passing to the prime limit. They are required separately
for each sign. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

theorem width_ge_seed {k : ℕ} (hk : 2 ≤ k) : (k : ℝ)^(-2 : ℝ) ≤ width k :=
  Real.rpow_le_rpow_of_exponent_le (cast_large hk).le (by norm_num)

theorem path_empty {k : ℕ} {u : ℝ} (hu : |u| = light k) :
    Path k 0 (fun _ => u) :=
  ⟨Nat.zero_le _, by simp [mass], fun _ _ => hu⟩

def InitialEstimate (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, |u| = light k → Seed (fun _ => u) 0 k A

def SharpMoves (c : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, |u| = light k →
    Moves (fun _ => u) 0 k (1/16000) (width k) c

theorem fixed_of_seed_moves {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (seed : InitialEstimate A) (moves : SharpMoves c) : FixedAudit.Target := by
  apply fixed_of_walk
  filter_upwards [eventually_ge_atTop 2, seed, moves, width_budget,
    budgets (show (0:ℝ) < 1/16000 by norm_num) hA hc (show (0:ℝ) < 4 by norm_num)]
    with k hk hs hm hw hb u hu
  obtain ⟨U⟩ := hb
  have he := (path_empty hu).gain hk (width_ge_seed hk) hc U (hs u hu) (hm u hu)
    (Nat.zero_le k) (by omega)
  rwa [total, mul_comm, hw] at he

end
end FixedCayley
