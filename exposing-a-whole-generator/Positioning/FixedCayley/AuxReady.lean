import Positioning.FixedCayley.AuxScale

/-! Common bounds for every prefix of the auxiliary process. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {k n : ℕ}

structure Auxiliary (k : ℕ) : Prop where
  scale : AuxScale (unitSize k) (auxCap k) (curvatureWeight k) (auxWidth k)
  sub : Subscale k
  rough : Rough k
  bound : ((displacement k)^2/4)⁻¹ ≤ auxCap k
  terminal : 2*auxWidth k + total k loss (auxWidth k) ≤ curvatureWeight k * displacement k

theorem auxiliary {c : ℝ} (ht : Short) (hm : Mixing c) (hc : 0 < c) :
    ∀ᶠ k in atTop, Auxiliary k := by
  filter_upwards [eventual_auxScale,eventual_subscale,rough hm hc ht,
    mag_escape 4 (by norm_num : -((-1/250:ℝ)*2) < 81/10000),
    mag_escape 3 (by norm_num [loss] : loss+(-53/1000) < -12/250+(-1/250))]
    with k h h' hr h₁ h₂
  refine ⟨h,h',hr,?_,?_⟩
  · rw [displacement,mag_pow,Nat.cast_ofNat,inv_div,div_eq_mul_inv,mag_inv]
    exact h₁
  · have hh := mag_mono (k := k) h'.two
      (by norm_num [loss] : (-53/1000:ℝ) ≤ loss+(-53/1000))
    rw [auxWidth,total_mag h'.two,curvatureWeight,displacement,mag_mul h'.two]
    linarith

namespace Auxiliary
variable (h : Auxiliary k)
include h

theorem two : 2 ≤ k := h.sub.two
theorem pos : 0 < (k:ℝ) := zero_lt_one.trans (cast_large h.two)
theorem seed_width : (k:ℝ)^(-2:ℝ) ≤ auxWidth k :=
  mag_mono h.two (by norm_num : (-2:ℝ) ≤ -53/1000)

theorem drift_pos : 0 < drift k := div_pos h.scale.wpos h.pos

theorem level (n : ℕ) : barrier k n + auxWidth k ≤ auxLevel k n :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.drift_pos.le)

theorem total_pos : 0 < total k loss (auxWidth k) :=
  mul_pos (mag_pos h.two _) h.scale.wpos

theorem end_le (hn : n ≤ k) :
    auxLevel k n + total k loss (auxWidth k) ≤ barrier k n + curvatureWeight k * displacement k := by
  have he : (n:ℝ)*drift k ≤ auxWidth k := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h.drift_pos.le).trans ?_
    rw [drift,mul_div_cancel₀ _ h.pos.ne']
  rw [auxLevel];linarith [h.terminal]

theorem level_upper (hn : n ≤ k) : auxLevel k n ≤ 4 := by
  have h₀ := mul_le_mul h.scale.vsmall h.sub.small h.sub.pos.le zero_le_one
  linarith [h.end_le hn,h.total_pos,barrier_le_three h.two hn]

theorem level_lower (n : ℕ) : 1 ≤ auxLevel k n :=
  (barrier_ge_one h.two n).trans ((le_add_of_nonneg_right h.scale.wpos.le).trans (h.level _))

theorem tpos : 0 < 1-displacement k := by linarith [h.sub.small]
theorem tle : 1-displacement k ≤ 1 := sub_le_self _ h.sub.pos.le

theorem shifted_upper {u : ℝ} (hu : |u| = light k) (hn : n ≤ k) : shiftedEdge k u n ≤ 4 := by
  unfold shiftedEdge
  linarith [(h.sub.window hu).upper n,h.sub.small,barrier_le_three h.two hn]

theorem shifted_lower {u : ℝ} (hu : |u| = light k) (hn : n ≤ k) : 1 ≤ shiftedEdge k u n := by
  linarith [h.sub.edge hu hn,barrier_ge_one (j := n) h.two,sq_nonneg (displacement k)]

end Auxiliary

theorem auxLevel_step (k n : ℕ) :
    auxLevel k (n+1) = auxLevel k n + step k + drift k := by
  rw [auxLevel,auxLevel,Nat.cast_succ,barrier_succ];ring

end
end FixedCayley
