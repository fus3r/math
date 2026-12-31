import Positioning.Models.Good

/-! A single good summand, with prescribed relative residual and
a test bounded away from zero independently of the sample size. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers

def distanceLoss (δ t : ℝ) := t + Real.sqrt (10*t/δ)

def admissible (δ R t : ℝ) :=
  t ≤ 1 ∧ δ^2/16 * 4 + (R^2)⁻¹ * (t + 2 * distanceLoss δ t)^2 +
    3 * distanceLoss δ t < δ^2/2

theorem tolerance {δ : ℝ} (hd : 0 < δ) (R : ℝ) : ∃ t, 0 < t ∧ admissible δ R t := by
  let f (t : ℝ) := δ^2/16 * 4 + (R^2)⁻¹ * (t + 2 * distanceLoss δ t)^2 +
    3 * distanceLoss δ t
  have hc : Continuous f := by unfold f distanceLoss; fun_prop
  have hz : f 0 < δ^2/2 := by
    simp only [f,distanceLoss,mul_zero,zero_div,Real.sqrt_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
    nlinarith
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < δ^2/2 :=
    (hc.continuousAt.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (0:ℝ), t < 1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',ht''⟩ :=
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (hu.and hh)).exists
  exact ⟨t,ht,ht'.le,ht''⟩

variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)
variable {a δ t R α : ℝ}
variable [Nonempty A] [Nonempty F] [Nonempty J]

variable [Fintype L] [Nonempty L] {x : T.Point}

theorem selection (hd : 0 < δ) (hR : 0 < R) (ht : 0 < t) (ht' : admissible δ R t)
    (he : error J ε ≤ t) (ha : δ ≤ |a|) (ha' : |a| ≤ 1) (hx : ‖x‖ = 1)
    (hr : ‖W.walk x - a • x‖ ≤ t) (hf : δ^2/2 ≤ ⟪W.slots x,x⟫) :
    ∃ D : T.Place, T.Valid D ∧ T.Stable D ∧ ∃ u ∈ T.exactAt D,
      ‖u‖ = 1 ∧ ‖W.block D u - a • u‖ ≤ R ∧ δ^2/16 < ⟪W.check D u,u⟫ := by
  by_contra! h
  obtain ⟨s,v,hs,hv,hz,hz'⟩ := W.good_sum hd ht ht'.1 he ha ha' hx hr
  let z := ∑ b ∈ s, v b
  change ‖x-z‖ ≤ distanceLoss δ t at hz'
  change ‖z‖ ≤ 2 at hz
  have htst := (abs_sub_le_iff.mp
    (quadratic_change W.slots_norm W.slots_sub x z)).1
  have h₁ : ⟪W.slots x,x⟫ - ⟪W.slots z,z⟫ ≤ 3 * distanceLoss δ t :=
    htst.trans (mul_le_mul (by linarith) hz' (norm_nonneg _) (by norm_num))
  have h₂ : ‖W.walk z - a • z‖ ≤ t + 2 * distanceLoss δ t :=
    (W.residual ha' x z).trans (add_le_add hr (mul_le_mul_of_nonneg_left hz' (by norm_num)))
  have h₃ : ⟪W.slots z,z⟫ ≤ δ^2/16 * 4 + (R^2)⁻¹ * (t + 2 * distanceLoss δ t)^2 := by
    refine (W.sum_alternative hs hv (by positivity) hR h).trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (show ‖z‖^2 ≤ 4 by nlinarith [norm_nonneg z]) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (by positivity)
  exact ht'.2.not_ge (hf.trans (by linarith only [h₁,h₃]))

end Sample

end
end Multiplicity.Models

