import Positioning.Adjacency.Inverses

/-! The conclusion in §12 for the original construction, as a statement
about simple graphs and their normalized adjacency eigenvalues. The
surviving labels may be chosen after the group is fixed. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Words.Construction MultiplicityAudit.AlphabetCut

def Retained {G I : Type} [Fintype G] [Group G] [DecidableEq I] (s : I → G)
    (M : ℕ) (δ : ℝ) : Prop :=
  Minimal M s ∧
  (∃ a : ℝ, IsLeast (spectrum (Graph.graph s)) a ∧ a ∈ Set.Icc (-δ) 0) ∧
  ((Graph.graph s).indepNum : ℝ) ≤ δ / (1+δ) * Fintype.card G

theorem retained {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I] [DecidableEq I]
    {s : I → G} {M : ℕ} (hm : Minimal M s)
    (hh : (∀ i, s i ≠ (s i)⁻¹) ∨ ∀ i, s i = (s i)⁻¹)
    {δ : ℝ} (hd : 0 ≤ δ) (h : LowerBound (fun i x => x * s i) δ) : Retained s M δ := by
  refine ⟨hm,interval hm.toDirections hh hd h,?_⟩
  obtain ⟨A,hA⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := Graph.graph s)
  have he := (Graph.independent_iff hm.toDirections A).mpr hA.isIndepSet
  rw [← hA.card_eq]
  exact (div_le_iff₀ (by positivity)).mp
    (he.hoffman (fun i => (Equiv.mulRight (s i)).bijective) hd h)

theorem original {M : ℕ} (hM : 0 < M) {η δ : ℝ} (hη : 0 < η) (hd : 0 < δ) :
    ∃ r : ℕ, ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, ∀ p ≥ P, ∀ [Fact p.Prime],
      Nonempty (Letters n p) ∧ ∀ A : Finset (Letters n p × K n p), η ≤ density A →
        Retained (fun i : A => colorStep M n p i) M δ := by
  obtain ⟨r,hr⟩ := Deletion.deletion M hη hd
  refine ⟨max r 1,fun n hn h6 => ?_⟩
  have : NeZero n := NeZero.of_pos (by omega)
  obtain ⟨P,hP⟩ := hr n (by omega) h6
  refine ⟨max P (max n (2*M+1)),fun p hp _ => ⟨packed_nonempty n p (by omega),?_⟩⟩
  intro A hA
  have : Nonempty A := by
    apply Finset.nonempty_coe_sort.mpr
    by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh,density,card_empty,Nat.cast_zero,zero_div] at hA
    exact hη.not_ge hA
  have hh : 2*M < p := by omega
  have hm := restrict_minimal _ (packed_minimal M n p hM hh)
  have hs := minimal_relabel _ (fun i : A => i.val) hm Subtype.val_injective
  exact retained hs (.inl fun i => oriented_label (n := n) hM hh i.val) hd.le (hP p (by omega) A hA).1

end
end Multiplicity.Adjacency

