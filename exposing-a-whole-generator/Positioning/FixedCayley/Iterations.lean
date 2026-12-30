import Positioning.FixedCayley.Pass

/-! Scheduling the passes. We can multiply the exponent by a fixed
factor bigger than one until it exceeds any prescribed dimension
exponent. Thus the loss in widths is logarithmic in k. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

variable {c D A r τ z : ℝ} {k : ℕ}

theorem growth_factor (hc : 0 < c) (hD : 0 < D) :
    ∃ r : ℝ, 1 < r ∧ ∀ x : ℝ, 0 < x → x ≤ D → x * r ≤ improve x c := by
  let a := min 1 (c/D)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hc hD)
  refine ⟨1 + a/4, by linarith, fun x hx hxD => ?_⟩
  have ha₁ : a ≤ 1 := min_le_left _ _
  have ha₂ : a * D ≤ c := (le_div_iff₀ hD).mp (min_le_right _ _)
  have hm : x*a ≤ min x c := by
    refine le_min (mul_le_of_le_one_right hx.le ha₁) ?_
    exact (mul_le_mul_of_nonneg_right hxD ha.le).trans (by rwa [mul_comm])
  unfold improve
  linarith

theorem cap_improve (hD : 0 < D) (hr : 1 < r)
    (h : ∀ x : ℝ, 0 < x → x ≤ D → x * r ≤ improve x c)
    (hz : 0 < z) :
    min (z*r) D ≤ improve (min z D) c := by
  rcases le_total z D with he | he
  · rw [min_eq_left he]
    exact (min_le_left _ _).trans (h z hz he)
  · rw [min_eq_right he]
    exact (min_le_right _ _).trans
      ((le_mul_of_one_le_right hD.le hr.le).trans (h D hD le_rfl))

theorem log_cost (hτ : 0 < τ) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * log (k : ℝ) ≤ (k : ℝ) ^ τ := by
  have hC : 0 < |C| + 1 := by positivity
  have he := ((isLittleO_log_rpow_atTop hτ).def (inv_pos.mpr hC))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1] with k hk hk'
  have hn : 1 ≤ (k : ℝ) := by exact_mod_cast hk'
  rw [Real.norm_of_nonneg (log_nonneg hn),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), le_inv_mul_iff₀ hC] at hk
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (log_nonneg hn)).trans hk

theorem power_passes (hτ : 0 < τ) (hA : 0 < A) (hr : 1 < r) (D : ℝ) (h : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ L : ℕ, D ≤ (k : ℝ) ^ (-A) * r ^ L ∧
      3 + L * (h : ℝ) ≤ (k : ℝ) ^ τ := by
  let c := (A+1) / log r
  have hl := log_pos hr
  have hc : 0 < c := by unfold c; positivity
  have h₁ : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h₁.eventually (eventually_ge_atTop 1),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop D),
    eventually_ge_atTop 1,log_cost hτ (3 + (c+1) * h)] with k hk hD hn hlog
  let L := ⌈c * log (k : ℝ)⌉₊
  have hr' : 0 < r := zero_lt_one.trans hr
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hn
  change 1 ≤ log (k : ℝ) at hk
  have hlog' := zero_le_one.trans hk
  refine ⟨L, ?_, ?_⟩
  · have hs : (k : ℝ) ^ (A+1) ≤ r ^ L := by
      rw [← log_le_log_iff (by positivity) (by positivity), log_rpow hk', log_pow]
      have hceil : c * log (k : ℝ) ≤ L := Nat.le_ceil _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hceil hl.le)
      unfold c
      field_simp
      exact le_rfl
    refine le_trans hD ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hk'.le (-A)))
    rw [← Real.rpow_add hk', neg_add_cancel_left, Real.rpow_one]
  · have hceil : (L : ℝ) ≤ c * log (k : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hc.le hlog')).le
    have hu := mul_le_mul_of_nonneg_right
      (hceil.trans (add_le_add_right hk _)) (Nat.cast_nonneg h : (0 : ℝ) ≤ _)
    linarith

/-- All indices and exponents here are deterministic and fixed before p varies. -/
structure Budget (k : ℕ) (A c D τ : ℝ) where
  count : ℕ
  cost : ℕ
  exponent : ℕ → ℝ
  pos : ∀ j, 0 < exponent j
  first : exponent 0 ≤ (k : ℝ) ^ (-A)
  succ : ∀ j, exponent (j+1) ≤ improve (exponent j) c
  last : D < exponent count
  card : D < cost * (c/4)
  fits : 3 + count * (cost : ℝ) ≤ (k : ℝ) ^ τ

theorem budgets (hτ : 0 < τ) (hA : 0 < A) (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, Nonempty (Budget k A c D τ) := by
  have hcap : 0 < D+1 := by linarith
  obtain ⟨r,hr,h⟩ := growth_factor hc hcap
  have hr' : 0 < r := zero_lt_one.trans hr
  obtain ⟨J,hJ⟩ := exists_nat_gt (D / (c/4))
  rw [div_lt_iff₀ (by positivity)] at hJ
  filter_upwards [power_passes hτ hA hr (D+1) J,eventually_ge_atTop 1] with k he hk
  obtain ⟨L,hl,hf⟩ := he
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨⟨L,J,fun j => min ((k : ℝ) ^ (-A) * r ^ j) (D+1), ?_, ?_, ?_, ?_, hJ, hf⟩⟩
  · exact fun _ => lt_min (by positivity) hcap
  · rw [pow_zero,mul_one]; exact min_le_left _ _
  · intro j
    rw [pow_succ, ← mul_assoc]
    exact cap_improve hcap hr h (by positivity)
  · rw [min_eq_right hl]
    linarith

end
end FixedCayley
