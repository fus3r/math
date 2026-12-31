import Positioning.Multiplicity.Restricted

/-!
The fourth moment bound is applied to conjugated tests. We only require
core orbit estimates on the actual differences and their conjugates.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

def Distinct (Y : L → G) : Prop :=
  ∀ i j, i ≠ j → Y i ≠ 1 → Y j ≠ 1 → Y i ≠ Y j

variable [Fintype L] (ρ : Rep G E)

theorem orbit_move (g : G) (Y : L → G) (c : L → ℝ) (x : E) :
    ρ g⁻¹ (orbit ρ Y c x) =
      orbit ρ (fun l => transport g (Y l)) c (ρ g⁻¹ x) := by
  simp only [orbit,action_avg,map_smul,← action,transport,mul_inv_cancel_right]

namespace Core
variable {I : Type*} [Fintype I] [DecidableEq I] {U : Channel G I} (C : Core U)
    (rev : Equiv.Perm I) (Y : L → G)

/-- This form of the inequality also makes sense on a limit summand.
The error t permits passage from the finite models. -/
def PowerBound (ε t : ℝ) : Prop :=
  ∀ s : Finset I, Channel.Closed rev s → ∀ g : G, ∀ c : L → ℝ, Mask Y c →
    (∀ l, c l ≠ 0 → ∀ i ∈ s, Quiet C.H (transport g (Y l)) i) →
    ∀ x : E, ‖x‖ ≤ 1 → ∀ n : ℕ,
    ‖((U.restrict s).op ρ)^[n] (ρ g⁻¹ (orbit ρ Y c x))‖^4 ≤
      Real.sqrt (1 / (Fintype.card L : ℝ) + t) + ε^(2*n)

theorem damped {ε t e : ℝ} {n : ℕ} (h : C.PowerBound ρ rev Y ε t)
    (he : 0 ≤ e)
    (h' : Real.sqrt (1 / (Fintype.card L : ℝ) + t) + ε^(2*n) ≤ e^4) (k : ℕ) :
    U.Damped ρ rev (Quiet C.H) Y k n e := by
  intro s hs p i c hc hu x hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) he (by decide : 4 ≠ 0)).mp
    ((h s hs (U.initial p i) c hc hu x hx n).trans h')

variable [Nonempty L] [Nonempty I] [FiniteDimensional ℝ E] [Fintype C.K] [Finite G]

theorem finite_power {r : I → C.K} (hr : ∀ i, U.amp i ≠ 0 → C.shift i = r i)
    (hs : U.Reversal rev) {ε : ℝ} (hε : 0 ≤ ε) (he : Mixing r ε)
    {t : ℝ} (ht : 0 ≤ t) (hd : Distinct Y)
    (h : ∀ i j, Y i ≠ 1 → Y j ≠ 1 → Y i ≠ Y j →
      ∀ g : G, ∀ z : E, ‖z‖ ≤ 1 →
        |coreAverage ρ C.K (transport g (Y i) * (transport g (Y j))⁻¹) z| ≤ t) :
    C.PowerBound ρ rev Y ε t := by
  intro s hu g c hc hq x hx n
  rw [orbit_move]
  have hx' : ‖ρ g⁻¹ x‖ ≤ 1 := by simpa
  apply C.restricted s ρ hc.1 hx' hq hr (U.restrict_sym ρ hs hu) hε he ht _ n
  intro i j hij hi hj
  have hi' : Y i ≠ 1 := fun hh => hi (hc.2 _ hh)
  have hj' : Y j ≠ 1 := fun hh => hj (hc.2 _ hh)
  exact h i j hi' hj' (hd i j hij hi' hj') _ _
    ((orbit_bound ρ _ _ hx').trans (expect_bound hc.1))

end Core

end
end Multiplicity

