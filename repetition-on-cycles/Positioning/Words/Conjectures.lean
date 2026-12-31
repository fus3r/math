import Positioning.Words.Deduction
import Positioning.Cayley.Inclusion

/-!
Expose the quantifiers for Theorem 1 and Corollary 2 of multiplicity.tex and
for the two Davies–Hatzel–Yepremyan conjectures, independently of the model used
to build the examples. The comparison input is an explicit hypothesis.
-/
namespace MultiplicityAudit
open Multiplicity.Words.Construction Graph Thinning Cayley

/-- The generating set is indexed injectively since Minimal implies Directions. -/
def CayleyGoal (M k : ℕ) (η : ℝ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (I : Type) (_ : Fintype I)
    (_ : DecidableEq I) (s : I → G),
    Function.Injective s ∧ Subgroup.closure (Set.range s) = ⊤ ∧ Minimal M s ∧
    (graph s).Connected ∧
    ((graph s).indepNum : ℝ) < η * Fintype.card G ∧
    (k : ℕ∞) ≤ (graph s).chromaticNumber

/-- The vertex and color sets are finite. The graph is nonempty on vertices. -/
def ProperGoal (M k : ℕ) (η : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (I : Type) (_ : Fintype I)
    (_ : DecidableEq I) (D : SimpleGraph V) (C : D.EdgeLabeling I),
    Proper C ∧ Repetition C M ∧ (D.indepNum : ℝ) < η * Fintype.card V ∧
    (k : ℕ∞) ≤ D.chromaticNumber

theorem both_goals {M k : ℕ} (hM : 0 < M) (hk : 0 < k) {η : ℝ} (hη : 0 < η)
    (h : Vanishing M) : CayleyGoal M k η ∧ ProperGoal M k η := by
  classical
  obtain ⟨n,p,hp,_,_,_,_,hgen,hm,hc,ha,hk',D,C,_,hproper,hr,ha',hk''⟩ :=
    deduction hM hk hη h
  exact ⟨⟨Γ M n p,inferInstance,inferInstance,Label n p,inferInstance,inferInstance,
            generating M n p,distinct hm.toDirections,hgen,hm,hc,ha,hk'⟩,
         ⟨Γ M n p,inferInstance,inferInstance,Label n p,inferInstance,inferInstance,
            D,C,hproper,hr,ha',hk''⟩⟩

theorem conditional_conjectures (h : ∀ M : ℕ, 0 < M → Vanishing M) :
    ∀ M k : ℕ, 0 < M → 0 < k → ∀ η : ℝ, 0 < η → CayleyGoal M k η ∧ ProperGoal M k η :=
  fun M _ hM hk _ hη => both_goals hM hk hη (h M hM)

end MultiplicityAudit
