import Positioning.Multiplicity.Damping

/-!
Prime-limit input on a single vector. Unlike the sufficient condition
in `finite_power`, this does not bound the average on all vectors in
a finite invariant space. The finite space can still contain larger
types, e.g. the trivial representation.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Filter Topology

namespace Core
variable {I : Type*} [Fintype L] (ρ : Rep G E) [Fintype I] [DecidableEq I]
    {U : Channel G I} (C : Core U) (rev : Equiv.Perm I) (Y : L → G)

variable [Nonempty L] [Nonempty I] [FiniteDimensional ℝ E] [Fintype C.K] [Finite G]

theorem pointwise {r : I → C.K} (hr : ∀ i, U.amp i ≠ 0 → C.shift i = r i)
    (hs : U.Reversal rev) {ε : ℝ} (hε : 0 ≤ ε) (he : Mixing r ε)
    {t : ℝ} (ht : 0 ≤ t) (hd : Distinct Y)
    {s : Finset I} (hu : Channel.Closed rev s) (g : G) {c : L → ℝ} (hc : Mask Y c)
    (hq : ∀ l, c l ≠ 0 → ∀ i ∈ s, Quiet C.H (transport g (Y l)) i)
    {x : E} (hx : ‖x‖ ≤ 1)
    (h : ∀ i j, c i ≠ 0 → c j ≠ 0 → Y i ≠ Y j →
      |coreAverage ρ C.K (transport g (Y i) * (transport g (Y j))⁻¹)
        (ρ g⁻¹ (orbit ρ Y c x))| ≤ t) (n : ℕ) :
    ‖((U.restrict s).op ρ)^[n] (ρ g⁻¹ (orbit ρ Y c x))‖^4 ≤
      Real.sqrt (1 / (Fintype.card L : ℝ) + t) + ε^(2*n) := by
  rw [orbit_move] at h ⊢
  have hx' : ‖ρ g⁻¹ x‖ ≤ 1 := by simpa
  apply C.restricted s ρ hc.1 hx' hq hr (U.restrict_sym ρ hs hu) hε he ht _ n
  intro i j hij hi hj
  exact h i j hi hj (hd i j hij (fun hh => hi (hc.2 _ hh)) (fun hh => hj (hc.2 _ hh)))

end Core

theorem pointwise_limit {Ω : Type*} {l : Filter Ω} [l.NeBot]
    {a t : Ω → ℝ} {z q ε : ℝ} {n : ℕ}
    (ha : Tendsto a l (𝓝 z)) (ht : Tendsto t l (𝓝 0))
    (h : ∀ᶠ i in l, (a i)^4 ≤ Real.sqrt (1/q + t i) + ε^(2*n)) :
    z^4 ≤ Real.sqrt (1/q) + ε^(2*n) := by
  refine le_of_tendsto_of_tendsto (ha.pow 4) ?_ h
  simpa only [add_zero] using
    ((tendsto_const_nhds (x := 1/q) |>.add ht).sqrt.add_const (ε^(2*n)))

end
end Multiplicity

