import Positioning.Multiplicity.Single
import Positioning.Multiplicity.Threshold

/-!
The good summand conclusion in §§5–9. The inputs separate the local
nilpotence height, invariance under the frame changes, and estimates
for powers of the walks on the inactive alphabets. In particular there
is no uniformity requirement in the path length on either of the
last two inputs.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Filter

namespace Trial
variable {A Ω : Type*} [DecidableEq A] [DecidableEq B] [DecidableEq J]
  [Fintype B] [Fintype J] [Nonempty B] [Nonempty J]
  (T : Trial B J) (dir : B → A × Bool) (ε : ℝ)

/-- The powers in this hypothesis have no assumed decay in q other
than the diagonal and finite-model errors in the commuting estimate. -/
def Local (f : Test B J) (N k : ℕ) : Prop :=
  ∃ (C : Core T.walk.joint) (rev : Equiv.Perm (B × J)) (s : B × J → Set T.group),
    T.walk.joint.Reversal rev ∧ (∀ i, C.H (rev i) = C.H i) ∧ C.duplicates ∧
    (∀ i, C.H i = Subgroup.closure (s i)) ∧
    C.Freedom dir N (f.eval T.walk T.old) s k ∧
    C.PowerBound T.rep rev (f.eval T.walk T.old) ε (1/Fintype.card T.slots)

variable {dir ε} {γ : ℝ} {l : Filter Ω} (W : Ω → Trial B J)

theorem estimates (hγ : 0 < γ) (hγ' : γ ≤ 1) (hP : (Stack.tree dir).Rare γ)
    (hm : 1 ≤ γ^8 * Fintype.card J) (hε : 0 ≤ ε) (he : ε ≤ (γ^4)^2/2)
    (hq : Tendsto (fun ω => Fintype.card (W ω).slots) l atTop)
    (h : ∀ f : Test B J, ∃ N, ∀ k, ∀ᶠ ω in l, (W ω).Local dir ε f N k) :
    PathEstimates W l (16*γ) γ := by
  intro f
  obtain ⟨N,hN⟩ := h f
  refine ⟨8*(N+1),?_⟩
  intro k hk t ht
  obtain ⟨σ,hσ,hσ'⟩ := overhead_choice (B × J) (show 0 < k by omega) ht
  obtain ⟨m,hm'⟩ := power_threshold (by positivity) hσ hε he
  refine ((hN k).and (hq.eventually hm')).mono fun ω hω => ?_
  obtain ⟨C,rev,s,hr,hi,hc,hg,hf,hu⟩ := hω.1
  let Y := f.eval (W ω).walk (W ω).old
  exact (W ω).path_counts f hγ hγ' hP hγ.le hγ' hm hk hσ.le hσ' hr
    (C.damped _ rev Y hu (by positivity) hω.2 k)
    (C.predictable dir N Y hi) (C.invisible dir N Y) (C.single dir N Y hc hg hf)

theorem high_test {M : ℕ} {D : ℝ} (hD : 0 < D) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hD' : D*(16*γ) < 1) (hP : (Stack.tree dir).Rare γ)
    (hm : 1 ≤ γ^8 * Fintype.card J) (hε : 0 ≤ ε) (he : ε ≤ (γ^4)^2/2)
    (hq : Tendsto (fun ω => Fintype.card (W ω).slots) l atTop)
    (hs : ∀ᶠ ω in l, (W ω).Short M)
    (h : ∀ f : Test B J, ∃ N, ∀ k, ∀ᶠ ω in l, (W ω).Local dir ε f N k)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ ω in l, ∀ c : (W ω).slots → ℝ, Mask (W ω).old c →
      ∀ u v, (W ω).walk.High (W ω).rep D u → (W ω).walk.High (W ω).rep D v →
      |𝔼 i, c i * ⟪u,(W ω).rep ((W ω).old i) v⟫| ≤ t := by
  have ha := estimates W hγ hγ' hP hm hε he hq h
  have hb : D*γ < 1 := by linarith only [hD',mul_pos hD hγ]
  refine (removal W hD (by positivity) hγ.le hD' hb hs ha .start ht).mono ?_
  intro ω hω c hc u v hu hv
  simpa only [Test.right,Test.eval,mul_one] using
    (mask_test (W ω).rep u v (Test.start.right (W ω).walk) hc).trans (hω _ _ hu hv)

end Trial

end
end Multiplicity

