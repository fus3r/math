import Positioning.Deletion.Packed

/-! Uniform weighted lower bound in the generated group of the
original construction, including arbitrary positive-density deletions. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words Words.Construction MultiplicityAudit MultiplicityAudit.AlphabetCut Cayley
variable {M n p : ℕ} [Fact p.Prime] {δ d : ℝ}

open Filter

abbrev walk (M n p : ℕ) [Fact p.Prime] (i : Letters n p × K n p) (x : grp M n p) :=
  x * colorStep M n p i

theorem uniform (M : ℕ) (hd : 0 < δ) :
    ∃ r : ℕ, ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      UniformLower (walk M n p) δ := by
  obtain ⟨r,hr⟩ := Weighted.comparison M (show 0 < δ/2 by positivity)
  refine ⟨max r 3,fun n hn h6 => ?_⟩
  obtain ⟨P,hP⟩ := hr n (le_trans (le_max_left ..) hn) h6
  have hh := sample (le_trans (le_max_right ..) hn) h6 ((2*M+1)^2) (show 0 < δ/2 by positivity)
  apply eventually_atTop.mp
  filter_upwards [hh,eventually_ge_atTop P,eventually_ge_atTop n,
    eventually_gt_atTop ((2*M+1)^2)] with p hu hp hn hL
  intro _
  simpa only [add_halves] using packed hL hn hu (hP p hp)

theorem deletion (M : ℕ) {η : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∃ r : ℕ, ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      ∀ A : Finset (Letters n p × K n p), η ≤ density A →
        LowerBound (fun i : A => walk M n p i) δ ∧
        ∀ S, Independent (fun i : A => walk M n p i) S → density S ≤ δ/(1+δ) := by
  obtain ⟨r,hr⟩ := uniform M (mul_pos hd hη)
  refine ⟨r,fun n hn h6 => ?_⟩
  obtain ⟨P,hP⟩ := hr n hn h6
  refine ⟨P,fun p hp _ A hA => ?_⟩
  have he := (hP p hp).delete (mul_pos hd hη).le A hη hA
  rw [mul_div_cancel_right₀ _ hη.ne'] at he
  have : Nonempty A := by
    apply Finset.nonempty_coe_sort.mpr
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,density,card_empty,Nat.cast_zero,zero_div] at hA
    exact hη.not_ge hA
  exact ⟨he,fun S h => h.hoffman (fun i => (Equiv.mulRight (colorStep M n p i)).bijective)
    hd.le he⟩

end
end Multiplicity.Deletion

