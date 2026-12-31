import Positioning.Selection.Cutoff

/-! Order of choices in the comparison. The scalar contraction
target, the number of shifts and the multiplicity are fixed before
asking for block words or specifying the rank. -/
namespace Multiplicity.Selection
open Models Models.Tower Finset Script Ultra Filter Topology
open Frames (Op Pattern Params)
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


structure Tuning (A J : Type) [Fintype A] [Fintype J] (δ ε t : ℝ) : Prop where
  positive : 0 < ε
  radius : 0 < t
  budget : (1/(Fintype.card A:ℝ)) / t^2 < δ^2/4
  small : admissible δ ((δ/2)*(δ^2/64)) t
  bad : error J ε ≤ t
  paths : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ (δ/2)⁻¹*(16*γ) < 1 ∧
    1 ≤ γ^24 * (2 * Fintype.card A) ∧ 1 ≤ γ^8 * Fintype.card J ∧ ε ≤ (γ^4)^2/2

theorem vanishes : Tendsto (fun n : ℕ => error (Fin n) (1/n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hm := (hh.mul_const 2).add hh
  simpa only [error,Layers.loss,Fintype.card_fin,zero_mul,add_zero,Real.sqrt_zero,mul_zero]
    using ((hh.add hm).sqrt.add (hm.sqrt.const_mul 2))

theorem tune {δ : ℝ} (hd : 0 < δ) :
    ∃ (a j : ℕ), 0 < a ∧ 0 < j ∧ ∃ ε t, Tuning (Fin a) (Fin j) δ ε t := by
  obtain ⟨t,ht,ht'⟩ := tolerance hd ((δ/2)*(δ^2/64))
  let γ := min 1 (δ/64)
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : (δ/2)⁻¹ * (16*γ) < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith [show γ ≤ δ/64 from min_le_right _ _]
  have hi : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨j,hj,hj',he,hb⟩ := ((eventually_gt_atTop 0).and
    (((hn.const_mul_atTop (show 0 < γ^8 by positivity)).eventually (eventually_ge_atTop 1)).and
    ((hi.eventually_lt_const (show 0 < (γ^4)^2/2 by positivity)).and
    (vanishes.eventually_lt_const ht)))).exists
  obtain ⟨a,ha,ha',hc⟩ := ((eventually_gt_atTop 0).and
    ((((hn.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_mul_atTop
      (show 0 < γ^24 by positivity)).eventually (eventually_ge_atTop 1)).and
    ((hi.div_const (t^2)).eventually_lt_const (show (0:ℝ)/t^2 < δ^2/4 by rw [zero_div]; positivity)))).exists
  refine ⟨a,j,ha,hj,1/j,t,by positivity,ht,?_,ht',hb.le,γ,hg,min_le_left _ _,hg',?_,?_,he.le⟩
  · simpa only [Fintype.card_fin] using hc
  · simpa only [Fintype.card_fin] using ha'
  · simpa only [Fintype.card_fin] using hj'

end
end Multiplicity.Selection

