import Positioning.Alphabet.AllBlocks
import Positioning.Weighted.Erase

/-! Binary deletion is free when all representation blocks are
available. Choose the retaining predicate by the sign of the desired
coefficient to control arbitrary weights with the same bound. -/
namespace Multiplicity.Weighted
open Words Finset MultiplicityAudit
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


open AllBlocks
variable {N K I : Type} [Group N] [Group K] [Fintype K] [Fintype N] [Fintype I]
  {α : K →* MulAut N} (s : I → N ⋊[α] K) (H : I → Subgroup N)
  [∀ i, Fintype (H i)]

def term (c : K → K → N → ℝ) (i : I) := 𝔼 g,
  (c g (g*(s i).right) (α g (s i).left) - 𝔼 d : H i, c g (g*(s i).right) d)

def Every (δ : ℝ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (π : Representation ℂ N E), Unitary π → ∀ v : K → E,
      ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
        |𝔼 i, w i * term s H (kernel π v) i| ≤ δ * 𝔼 g, ‖v g‖^2

def Deletes (H : I → Subgroup N) :=
  ∀ P : I → Prop, ∃ φ : N →* N, ∀ i, ∀ x ∈ H i, φ x = if P i then x else 1

omit [Group K] [Fintype K] [Group N] [Fintype N] in
theorem weights (f w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1)
    {r : ℝ} (h : ∀ P : I → Prop, |𝔼 i, if P i then f i else 0| ≤ r) :
    |𝔼 i, w i * f i| ≤ r := by
  refine abs_le.mpr ⟨(abs_le.mp (h fun i => f i < 0)).1.trans ?_,
    le_trans ?_ (abs_le.mp (h fun i => 0 ≤ f i)).2⟩
  · apply expect_le_expect
    intro i _
    split
    · nlinarith [hw' i]
    exact mul_nonneg (hw _) (le_of_not_gt ‹_›)
  apply expect_le_expect
  intro i _
  split
  · nlinarith [hw' i]
  exact mul_nonpos_of_nonneg_of_nonpos (hw _) (le_of_not_ge ‹_›)

omit [Fintype N] in
theorem pullback {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : Representation ℂ N E) (v : K → E)
    (hs : ∀ i g, α g (s i).left ∈ H i)
    (P : I → Prop) (φ : N →* N)
    (hφ : ∀ i, ∀ x ∈ H i, φ x = if P i then x else 1) :
    test s H (kernel (π.comp φ) v) = 𝔼 i, if P i then term s H (kernel π v) i else 0 := by
  apply expect_congr rfl
  intro i _
  have hh (d : H i) : φ d = if P i then (d:N) else 1 := hφ i d d.property
  by_cases hi : P i
  · simp only [term,kernel,MonoidHom.comp_apply,hφ i _ (hs i _),hh,hi,ite_true]
  simp only [kernel,MonoidHom.comp_apply,hφ i _ (hs i _),hh,hi,ite_false,
    Fintype.expect_const,sub_self]

omit [Fintype N] in
theorem every {δ : ℝ} (h : EveryBlock s H δ) (hs : ∀ i g, α g (s i).left ∈ H i)
    (hd : Deletes H) : Every s H δ := by
  intro E _ _ _ π hπ v w hw hw'
  refine weights _ _ hw hw' fun P => ?_
  obtain ⟨φ,hφ⟩ := hd P
  rw [← pullback s H π v hs P φ hφ]
  exact h E (π.comp φ) (fun u => hπ (φ u)) v

end
end Multiplicity.Weighted

