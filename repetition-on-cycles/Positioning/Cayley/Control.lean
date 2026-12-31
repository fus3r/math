import Positioning.Cayley.Comparison
import Positioning.Cayley.Spectral

/-! Uniform control of weighted errors in multiplicity.tex, §12.
The argument uses the norm on the whole space, including constants. -/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]

def discrepancy (step : I → X → X) (P : I → Resampler X)
    (w : I → ℝ) (g : X → ℝ) (x : X) :=
  𝔼 i, w i * (g (step i x) - (P i).avg g x)

/-- A bound for the squared L² norm of each weighted difference. -/
def Controls (step : I → X → X) (P : I → Resampler X) (Δ : ℝ) : Prop :=
  ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → ∀ g,
    pair (discrepancy step P w g) (discrepancy step P w g) ≤ Δ^2 * pair g g

variable {step : I → X → X} {P : I → Resampler X} {Δ : ℝ}

theorem pair_nonneg (f : X → ℝ) : 0 ≤ pair f f :=
  expect_nonneg fun _ _ => mul_self_nonneg _

theorem pair_sq (f g : X → ℝ) : pair f g ^ 2 ≤ pair f f * pair g g := by
  simpa only [pair, sq] using expect_mul_sq_le_sq_mul_sq univ f g

theorem pair_discrepancy (step : I → X → X) (P : I → Resampler X)
    (w : I → ℝ) (f g : X → ℝ) :
    pair f (discrepancy step P w g) =
      𝔼 i, w i * (pair f (g ∘ step i) - pair ((P i).avg f) ((P i).avg g)) := by
  simp_rw [← Resampler.pair_avg]
  simp only [pair, discrepancy, mul_expect, ← expect_sub_distrib, Function.comp_apply]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

theorem Controls.bilinear (ctrl : Controls step P Δ) (hd : 0 ≤ Δ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (f g : X → ℝ) :
    |𝔼 i, w i * (pair f (g ∘ step i) - pair ((P i).avg f) ((P i).avg g))| ≤
      Δ * Real.sqrt (pair f f) * Real.sqrt (pair g g) := by
  rw [← pair_discrepancy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (pair_nonneg f), Real.sq_sqrt (pair_nonneg g)]
  refine (pair_sq _ _).trans ?_
  rw [mul_assoc, mul_left_comm (Δ^2)]
  exact mul_le_mul_of_nonneg_left (ctrl w hw hw' g) (pair_nonneg f)

theorem Controls.diagonal (ctrl : Controls step P Δ) (hd : 0 ≤ Δ)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (f : X → ℝ) :
    |𝔼 i, w i * (pair f (f ∘ step i) - pair ((P i).avg f) ((P i).avg f))| ≤
      Δ * pair f f := by
  simpa only [mul_assoc, Real.mul_self_sqrt (pair_nonneg f)]
    using ctrl.bilinear hd w hw hw' f f

theorem Controls.uniformLower (ctrl : Controls step P Δ) (hd : 0 ≤ Δ) :
    UniformLower step Δ := by
  intro w hw hw' f
  have ha := (abs_le.mp (ctrl.diagonal hd w hw hw' f)).1
  rw [neg_mul]
  refine ha.trans (expect_le_expect fun i _ => ?_)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (pair_nonneg _)) (hw i)

theorem Controls.absolute (ctrl : Controls step P Δ) (hd : 0 ≤ Δ) (f g : X → ℝ) :
    (𝔼 i, |pair f (g ∘ step i) - pair ((P i).avg f) ((P i).avg g)|) ≤
      2 * (Δ * Real.sqrt (pair f f) * Real.sqrt (pair g g)) := by
  let d i := pair f (g ∘ step i) - pair ((P i).avg f) ((P i).avg g)
  let w i : ℝ := if 0 ≤ d i then 1 else 0
  have h0 i : 0 ≤ w i := by unfold w; split <;> simp
  have h1 i : w i ≤ 1 := by unfold w; split <;> simp
  have h (i) : |d i| = w i * d i - (1 - w i) * d i := by
    unfold w
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (lt_of_not_ge ‹_›)]
  change (𝔼 i, |d i|) ≤ _
  simp_rw [h, expect_sub_distrib, two_mul]
  rw [sub_eq_add_neg]
  exact add_le_add (abs_le.mp (ctrl.bilinear hd w h0 h1 f g)).2
    (neg_le.mpr (abs_le.mp (ctrl.bilinear hd (fun i => 1 - w i)
      (fun i => sub_nonneg.mpr (h1 i)) (fun i => sub_le_self _ (h0 i)) f g)).1)

end
end Cayley
