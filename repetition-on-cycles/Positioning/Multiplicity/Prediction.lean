import Positioning.Multiplicity.Variations

/-!
Deriving the unrestricted product sets of §8. The orientation symmetry
uses only equality of the two private subgroups for an edge and its reverse.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Variations
variable {I Ω : Type*} {k : ℕ} (V : Variations G I L Ω k)
    {D R S : Finset (Fin k)} {z p : Path I k} {l : L}

variable (U : Channel G I) (Y : L → G)

/-- Include the actual conjugation test among the possible variations
after removing the outer core substitution. -/
def Includes : Prop :=
  ∀ D l p t a, (∀ ω, Quiet V.privateGroup
    (state (V.old D l ω) (V.factors D p ω) t) a) →
    Quiet V.privateGroup (transport (U.initial p t) (Y l)) a

variable [Fintype I]

open scoped Classical in
def permitted (D R : Finset (Fin k)) (l : L) (z : Path I k) (t : Fin k) :=
  univ.filter (V.allows D R l z t)

@[simp] theorem permitted_iff {t : Fin k} {a : I} :
    a ∈ V.permitted D R l z t ↔ V.allows D R l z t a := by
  classical
  simp [permitted]

theorem closed {rev : Equiv.Perm I} (hr : ∀ i, V.privateGroup (rev i) = V.privateGroup i)
    (t : Fin k) : Channel.Closed rev (V.permitted D R l z t) := by
  intro i
  simp only [permitted_iff,allows,Quiet,hr]

variable [DecidableEq I]

theorem real_quiet (hw : V.Includes U Y) (hd : D ⊆ R) (t : Fin k)
    (hp : Channel.Eligible (U.stages R z (V.permitted D R l z)) t p) :
    ∀ a ∈ V.permitted D R l z t, Quiet V.privateGroup
      (transport (U.initial (blend R z p) t) (Y l)) a := by
  have hh : ∀ i < t, i ∉ R → V.allows D R l z i (p i) := by
    intro i hi h
    have hu := hp i hi
    rw [U.stages_amp] at hu
    exact V.permitted_iff.mp ((of_not_not fun hm => hu (ite_eq_right hm)) h)
  intro a ha
  apply hw D
  intro ω
  rw [V.match_of_allowed hd t hh]
  exact V.permitted_iff.mp ha ω

theorem predict (hw : V.Includes U Y) {rev : Equiv.Perm I}
    (hr : ∀ i, V.privateGroup (rev i) = V.privateGroup i) :
    U.Predictable Y rev (Quiet V.privateGroup) V.active := by
  classical
  intro D _ S _ z l
  let R := D ∪ S
  have hd : D ⊆ R := subset_union_left
  have hs : S ⊆ R := subset_union_right
  refine ⟨⟨if V.pattern D S R l z then 1 else 0, by split <;> simp,
    V.permitted D R l z, ?_, fun t _ => V.closed hr t,
    fun _ t _ p hp => V.real_quiet U Y hw hd t hp⟩⟩
  intro p
  rw [Channel.part,U.stages_cost]
  change (if V.active D l (blend R z p) = S then U.cost (blend R z p) else 0) = _
  have he := V.predicts (z := z) (p := p) (l := l) hd hs
  simp only [permitted_iff,he]
  by_cases hh : V.pattern D S R l z <;> simp [hh,R]

end Variations

end
end Multiplicity

