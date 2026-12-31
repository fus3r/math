import Positioning.Ultra.Lift

/-! The real inner product of two classes is the limit on any representatives. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f g : ∀ i, E i}
variable {x y z : Space E}

def pairing (x y : Space E) : ℝ := limit fun i => ⟪rep x i,rep y i⟫

theorem Lift.pair (h : Lift f x) (h' : Lift g y) :
    Tendsto (fun i => ⟪f i,g i⟫) along (𝓝 (pairing x y)) := by
  have he := (represents x).inner_eq h (represents y)
  have he' := (represents y).inner_eq h' h
  simp only [real_inner_comm (f _) _] at he'
  rw [pairing,he,he']
  exact h.bdd.inner h'.bdd

theorem Lift.length (h : Lift f x) :
    Tendsto (fun i => ‖f i‖) along (𝓝 (Real.sqrt (pairing x x))) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using (h.pair h).sqrt

@[instance_reducible] def core (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] :
    InnerProductSpace.Core ℝ (Space E) where
  inner := pairing
  conj_inner_symm x y := by
    change pairing y x = pairing x y
    apply tendsto_nhds_unique ((represents y).pair (represents x))
    simpa only [real_inner_comm (rep x _) _] using (represents x).pair (represents y)
  re_inner_nonneg x := by
    change 0 ≤ pairing x x
    exact ge_of_tendsto ((represents x).pair (represents x))
      (.of_forall fun _ => real_inner_self_nonneg)
  add_left x y z := by
    change pairing (x+y) z = pairing x z + pairing y z
    apply tendsto_nhds_unique (((represents x).add (represents y)).pair (represents z))
    simp only [inner_add_left]
    exact ((represents x).pair (represents z)).add ((represents y).pair (represents z))
  smul_left x y c := by
    change pairing (c • x) y = c * pairing x y
    apply tendsto_nhds_unique (((represents x).smul c).pair (represents y))
    simp only [real_inner_smul_left]
    exact ((represents x).pair (represents y)).const_mul c
  definite x h := by
    change pairing x x = 0 at h
    apply (represents x).is_zero.mpr
    simpa only [h,Real.sqrt_zero] using (represents x).length

instance spaceNorm : NormedAddCommGroup (Space E) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Space E) _ _ _ (core E)

instance spaceInner : InnerProductSpace ℝ (Space E) := InnerProductSpace.ofCore (core E).toCore

theorem Lift.inner (h : Lift f x) (h' : Lift g y) :
    Tendsto (fun i => ⟪f i,g i⟫) along (𝓝 ⟪x,y⟫) := h.pair h'

theorem Lift.norm (h : Lift f x) : Tendsto (fun i => ‖f i‖) along (𝓝 ‖x‖) := by
  simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using (h.inner h).sqrt

theorem Lift.norm_le {c : ℝ} (h : Lift f x) (hc : ∀ᶠ i in along, ‖f i‖ ≤ c) :
    ‖x‖ ≤ c := le_of_tendsto h.norm hc

theorem Lift.norm_eq {c : ℝ} (h : Lift f x) (hc : ∀ᶠ i in along, ‖f i‖ = c) :
    ‖x‖ = c := tendsto_nhds_unique h.norm (tendsto_const_nhds.congr' (hc.mono fun _ e => e.symm))

end
end Multiplicity.Ultra

