import Positioning.Cayley.Mean
import Mathlib.Analysis.Real.Sqrt

/-! Spectral lower bounds, deletion and chromatic numbers with normalized counting measure. -/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]

def LowerBound (step : I → X → X) (θ : ℝ) : Prop :=
  ∀ f : X → ℝ, (𝔼 x, f x) = 0 → -θ * pair f f ≤ form step f

def weighted (step : I → X → X) (w : I → ℝ) (f : X → ℝ) : ℝ :=
  𝔼 i, w i * pair f (f ∘ step i)

/-- The denominator here is the original degree, including omitted labels. -/
def UniformLower (step : I → X → X) (δ : ℝ) : Prop :=
  ∀ (w : I → ℝ), (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) →
    ∀ f : X → ℝ, -δ * pair f f ≤ weighted step w f

def center (f : X → ℝ) (x : X) := f x - 𝔼 y, f y

variable [Nonempty X]

theorem center_mean (f : X → ℝ) : (𝔼 x, center f x) = 0 := by
  simp only [center, expect_sub_distrib, Fintype.expect_const, sub_self]

theorem center_pair (f : X → ℝ) (e : X → X) (he : Function.Bijective e) :
    pair (center f) (center f ∘ e) = pair f (f ∘ e) - (𝔼 x, f x)^2 := by
  have hm := Fintype.expect_bijective e he (fun x => f (e x)) f fun _ => rfl
  simp only [pair, center, Function.comp_apply, sub_mul, mul_sub, expect_sub_distrib,
    ← expect_mul, ← mul_expect, Fintype.expect_const, hm]
  ring

theorem center_norm (f : X → ℝ) : pair (center f) (center f) = pair f f - (𝔼 x, f x)^2 :=
  center_pair f id Function.bijective_id

variable [Nonempty I]
variable {step : I → X → X} {θ δ η : ℝ}

theorem LowerBound.all (hb : LowerBound step θ) (he : ∀ i, Function.Bijective (step i))
    (f : X → ℝ) : (𝔼 x, f x)^2 - θ * (pair f f - (𝔼 x, f x)^2) ≤ form step f := by
  have h := hb _ (center_mean f)
  rw [center_norm, form] at h
  simp_rw [fun i => center_pair f _ (he i)] at h
  rw [expect_sub_distrib, Fintype.expect_const] at h
  unfold form
  linarith

/-- Hoffman's ratio bound. No connectivity assumption is used. -/
theorem Independent.hoffman {S : Finset X} (h : Independent step S)
    (he : ∀ i, Function.Bijective (step i)) (ht : 0 ≤ θ) (hb : LowerBound step θ) :
    density S ≤ θ / (1 + θ) := by
  have a := hb.all he (ind S)
  rw [mean_ind, pair_ind, h.vanish] at a
  rcases (density_nonneg S).eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ hp
  nlinarith

omit [Nonempty X] [Nonempty I] in
theorem weighted_delete (step : I → X → X) (A : Finset I) (f : X → ℝ) :
    weighted step (ind A) f = density A * form (fun i : A => step i) f := by
  classical
  unfold weighted form pair density
  rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, ← Fintype.card_coe A,
    Fintype.card_mul_expect]
  simp only [ind, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
    univ_inter]
  rw [← sum_attach A]
  rfl

omit [Nonempty X] [Nonempty I] in
/-- Passing from weights to an arbitrary surviving set of positive relative size. -/
theorem UniformLower.delete (hu : UniformLower step δ) (hd : 0 ≤ δ)
    (A : Finset I) (hη : 0 < η) (hA : η ≤ density A) :
    LowerBound (fun i : A => step i) (δ / η) := by
  intro f _
  have aux := hu (ind A) (ind_nonneg A) (ind_le A) f
  rw [weighted_delete] at aux
  have hf : 0 ≤ pair f f := expect_nonneg fun x _ => mul_self_nonneg _
  apply le_of_mul_le_mul_left _ (hη.trans_le hA)
  refine le_trans ?_ aux
  calc
    _ ≤ η * (-(δ / η) * pair f f) :=
      mul_le_mul_of_nonpos_right hA (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hf)
    _ = _ := by field_simp

omit [Nonempty I] [Fintype I] in
/-- Each vertex colour class is independent. -/
theorem chromatic {C : Type*} [Fintype C] (color : X → C)
    (proper : ∀ i x, color x ≠ color (step i x))
    (bound : ∀ S, Independent step S → density S ≤ θ) :
    1 ≤ (Fintype.card C : ℝ) * θ := by
  classical
  let S (c : C) := univ.filter (fun x => color x = c)
  have hc : ∀ c, density (S c) ≤ θ := by
    intro c
    apply bound
    intro i x hx hx'
    exact proper i x (((mem_filter.mp hx).2).trans (mem_filter.mp hx').2.symm)
  have tot : ∑ c, (S c).card = Fintype.card X := by
    simpa [S] using (card_eq_sum_card_fiberwise
      (show Set.MapsTo color (↑(univ : Finset X)) ↑(univ : Finset C)
        from fun _ _ => mem_univ _)).symm
  have hl := sum_le_sum (s := univ) (fun c _ => hc c)
  unfold density at hl
  simp_rw [div_eq_mul_inv] at hl
  rw [← sum_mul, ← Nat.cast_sum, tot, mul_inv_cancel₀ (by positivity), sum_const,
    card_univ, nsmul_eq_mul] at hl
  exact hl

end
end Cayley
