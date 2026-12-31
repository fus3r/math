import Positioning.Cayley.Mean
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The indicator argument of multiplicity.tex §2, with a direct variant.
The comparison hypothesis is a lower quadratic-form
bound, so only the relevant side of a norm estimate is required.
-/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]

theorem Resampler.nonneg (P : Resampler X) {f : X → ℝ} (hf : 0 ≤ f) :
    0 ≤ P.avg f := P.zero ▸ P.mono hf

/-- On each fibre, the average of the product is at most either average. -/
theorem Resampler.overlap [Nonempty X] (P : Resampler X) (S : Finset X)
    (R : X → X) : pair (ind S) (ind S ∘ R) ^ 2 ≤ pair (ind S) (P.avg (ind S ∘ R)) := by
  let h (x : X) := ind S x * ind S (R x)
  have hh : 0 ≤ h := fun x => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  have hl : h ≤ ind S := fun x =>
    mul_le_of_le_one_right (ind_nonneg _ _) (ind_le _ _)
  have hr : h ≤ ind S ∘ R := fun x =>
    mul_le_of_le_one_left (ind_nonneg _ _) (ind_le _ _)
  rw [P.pair_avg]
  change (𝔼 x, h x)^2 ≤ _
  rw [← P.mean h]
  refine (mean_sq _).trans (expect_le_expect fun x _ => ?_)
  rw [sq]
  exact mul_le_mul (P.mono hl x) (P.mono hr x)
    (P.nonneg hh x) (P.nonneg (fun z => ind_nonneg S z) x)

def resampledForm (P : I → Resampler X) (R : I → X → X) (f : X → ℝ) : ℝ :=
  𝔼 i, pair f ((P i).avg (f ∘ R i))

/-- The nontrivial part of each Fourier block need only be bounded below. -/
def Compares (step : I → X → X) (P : I → Resampler X) (R : I → X → X) (δ : ℝ) : Prop :=
  ∀ f, resampledForm P R f - form step f ≤ δ * pair f f

variable [Nonempty X] [Nonempty I]
variable {P : I → Resampler X} {R step : I → X → X} {δ θ : ℝ} {S : Finset X}

theorem Independent.overlap (h : Independent step S) (comp : Compares step P R δ) :
    form R (ind S) ^ 2 ≤ δ * density S := by
  have ha := comp (ind S)
  rw [h.vanish, sub_zero, pair_ind] at ha
  exact (mean_sq _).trans ((expect_le_expect fun i _ =>
    (P i).overlap S (R i)).trans ha)

/-- Convenient exact form before taking cube roots. -/
theorem Independent.cubic (h : Independent step S) (comp : Compares step P R δ)
    (hδ : 0 ≤ δ) (mix : density S ^ 2 ≤ form R (ind S)) :
    density S ^ 3 ≤ δ := by
  rcases (density_nonneg S).eq_or_lt with hz | hp
  · simpa [← hz] using hδ
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (density S ^ 2)^2 := by ring
    _ ≤ form R (ind S) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) mix _
    _ ≤ _ := h.overlap comp

/-- Direct estimate. Here θ is the cost of the core walk and
δ the cost of replacing generator steps by orbit averages. -/
theorem Independent.direct (h : Independent step S) (comp : Compares step P R δ)
    (hθ : 0 ≤ θ) (hd : 0 ≤ δ) (mix : density S ^ 2 - θ * density S ≤ form R (ind S)) :
    density S ≤ 2 * θ + (4 * δ) ^ (1 / (3 : ℝ)) := by
  by_cases hs : density S ≤ 2 * θ
  · exact hs.trans (le_add_of_nonneg_right (by positivity))
  have hp : 0 < density S := by linarith
  have hb : (density S)^2 / 2 ≤ form R (ind S) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) hp.le]
  have hc : (density S)^3 ≤ 4 * δ := by
    apply le_of_mul_le_mul_right _ hp
    have hu := (pow_le_pow_left₀ (by positivity) hb 2).trans (h.overlap comp)
    nlinarith
  apply le_add_of_nonneg_of_le (by positivity)
  rw [one_div, Real.le_rpow_inv_iff_of_pos hp.le (by positivity) (by norm_num)]
  simpa using hc

section Uniform
variable {Y K : Type*} [Fintype Y] [Nonempty Y] [Fintype K] [Nonempty K]

omit [Nonempty I] [Nonempty Y] [Nonempty K] in
/-- With every core shift equally represented, averaging in the label
is precisely the orthogonal projection onto functions constant on the core. -/
theorem uniform_core (shift : I → K → K)
    (uniform : ∀ (k : K) (f : K → ℝ), (𝔼 i, f (shift i k)) = 𝔼 k', f k')
    (f : Y × K → ℝ) :
    form (fun i z => (z.1, shift i z.2)) f = 𝔼 y, (𝔼 k, f (y,k))^2 := by
  unfold form pair
  rw [expect_comm, mean_prod]
  simp only [Function.comp_apply, ← mul_expect]
  apply expect_congr rfl
  intro y _
  have hu (k) : (𝔼 i, f (y, shift i k)) = 𝔼 k', f (y,k') :=
    uniform k fun k' => f (y,k')
  simp_rw [hu, ← expect_mul, sq]

/-- The deduction in multiplicity.tex §2. -/
theorem uniform_independence (shift : I → K → K)
    (uniform : ∀ (k : K) (f : K → ℝ), (𝔼 i, f (shift i k)) = 𝔼 k', f k')
    {walk : I → Y × K → Y × K} {Q : I → Resampler (Y × K)}
    (comp : Compares walk Q (fun i z => (z.1, shift i z.2)) δ) (hδ : 0 ≤ δ)
    {A : Finset (Y × K)} (h : Independent walk A) : density A ^ 3 ≤ δ := by
  apply h.cubic comp hδ
  rw [uniform_core shift uniform, ← mean_ind, mean_prod]
  exact mean_sq _

end Uniform
end
end Cayley
