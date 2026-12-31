import Positioning.Multiplicity.Series
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Test removal, multiplicity.tex §9. The base and duplicate alphabets are
fixed, while the group, representation and number of slots may all vary.
The conclusion is uniform over the high spectral space and all slot weights.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Filter Real

theorem choose_length {C a b ε : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : C*a < 1) (hb' : C*b < 1) (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, ∃ t : ℝ, 0 < t ∧
      C^k * ((a^k + t) + √((b^k)^2 + t^2)) ≤ ε := by
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity) ha'
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε/4 by positivity) hb'
  let k := N+i+j
  let t := (ε/4) / C^k
  have ht : 0 < t := by unfold t; positivity
  have hi' := (pow_le_pow_of_le_one (mul_nonneg hC.le ha) ha'.le
    (show i ≤ k by unfold k; omega)).trans hi.le
  have hj' := (pow_le_pow_of_le_one (mul_nonneg hC.le hb) hb'.le
    (show j ≤ k by unfold k; omega)).trans hj.le
  rw [mul_pow] at hi' hj'
  have he : C^k * t = ε/4 := mul_div_cancel₀ _ (by positivity)
  have hs : √((b^k)^2 + t^2) ≤ b^k + t := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [mul_nonneg (pow_nonneg hb k) ht.le]
  refine ⟨k,by unfold k; omega,t,ht,?_⟩
  linarith only [hi', hj', he, mul_le_mul_of_nonneg_left hs (pow_nonneg hC.le k)]

/-- One compressed summand of the sampled walk. Slot weights may mask
all trivial tests, including any pairs deleted by compression. -/
structure Trial (B J : Type*) where
  group : Type*
  [grp : Group group]
  space : Type*
  [add : NormedAddCommGroup space]
  [ip : InnerProductSpace ℝ space]
  slots : Type*
  [fin : Fintype slots]
  [ne : Nonempty slots]
  walk : Walk group B J
  rep : Rep group space
  old : slots → group

attribute [instance] Trial.grp Trial.add Trial.ip Trial.fin Trial.ne

namespace Trial

variable [Fintype B] [Fintype J] (T : Trial B J)

def Short (h : ℕ) : Prop := Nonempty (Series T.walk T.old h)

def Small (C : ℝ) (f : Test B J) (e : ℝ) : Prop :=
  ∀ u v, T.walk.High T.rep C u → T.walk.High T.rep C v →
    testMean T.rep u v (f.right T.walk) (f.eval T.walk T.old) ≤ e

/-- Estimates of §§7–8 at one length. No comparison at a deeper
template is included here. -/
def Counts (a b : ℝ) (f : Test B J) (k : ℕ) (t : ℝ) : Prop :=
  ∃ (s d : T.slots → Path B k → Path J k → ℝ),
    (∀ l r i, T.walk.weight r i = s l r i + d l r i) ∧
    Few T.rep (f.eval T.walk T.old) T.walk.run s (a^k + t) ∧
    Many (f.eval T.walk T.old) T.walk.run d ((b^k)^2)

theorem at_end {C e : ℝ} {h : ℕ} (hT : T.Short h) (f : Test B J) (hf : h ≤ f.depth)
    (he : 0 ≤ e) : T.Small C f e := by
  obtain ⟨S⟩ := hT
  intro u v _ _
  simpa only [testMean, S.terminate f hf, score_one, Fintype.expect_const] using he

variable [Nonempty B] [Nonempty J]

theorem reduce {C a b t e : ℝ} {f : Test B J} {k : ℕ} (ha : 0 ≤ a) (ht : 0 < t)
    (hc : T.Counts a b f k t)
    (h : ∀ (r : Path B k) (i j : Path J k), T.Small C (f.compare r i j) (t^2))
    (he : C^k * ((a^k+t) + √((b^k)^2 + t^2)) ≤ e) : T.Small C f e := by
  obtain ⟨s,d,hs,hf,hd⟩ := hc
  intro u v hu hv
  obtain ⟨z,hz,hz'⟩ := hu.2 k
  rw [T.walk.expand] at hz'
  refine le_trans (remove_step T.rep (f.eval T.walk T.old) (f.right T.walk) T.walk.run
    hv.1 hz hs hz' hf (by positivity) hd (e := t^2) ?_) he
  exact fun r i j => h r i j v v hv hv

variable {Ω : Type*} {l : Filter Ω} (A : Ω → Trial B J)

def PathEstimates (l : Filter Ω) (a b : ℝ) : Prop :=
  ∀ f : Test B J, ∃ N, ∀ k ≥ N, ∀ t : ℝ, 0 < t → ∀ᶠ ω in l, (A ω).Counts a b f k t

/-- Downward induction on word order. At any fixed stage we first choose
one path length and then apply the induction hypothesis to the finite
set of conditional pairs at that length. -/
theorem removal {h : ℕ} {C a b : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : C*a < 1) (hb' : C*b < 1)
    (hs : ∀ᶠ ω in l, (A ω).Short h) (hc : PathEstimates A l a b)
    (f : Test B J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ω in l, (A ω).Small C f ε := by
  suffices hh : ∀ r : ℕ, ∀ f : Test B J, h ≤ f.depth + r →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ ω in l, (A ω).Small C f ε from
    hh h f (by omega) _ hε
  intro r
  induction r with
  | zero =>
    intro f hf ε he
    exact hs.mono fun ω hω => (A ω).at_end hω f (by omega) he.le
  | succ r ih =>
    intro f hf ε he
    obtain ⟨N,hN⟩ := hc f
    obtain ⟨k,hk,t,ht,he'⟩ := choose_length hC ha hb ha' hb' he N
    have hu : ∀ᶠ ω in l, ∀ (r' : Path B k) (i j : Path J k),
        (A ω).Small C (f.compare r' i j) (t^2) := by
      simp only [Filter.eventually_all]
      intro r' i j
      exact ih _ (by rw [Test.depth]; omega) _ (by positivity)
    exact ((hN k hk t ht).and hu).mono fun ω hω => (A ω).reduce ha ht hω.1 hω.2 he'

end Trial

end
end Multiplicity

