import Positioning.FixedCayley.Prepend

/-! An upper edge estimate with one extra preliminary letter gives
the next scalar positivity test by rescaling that letter. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n s k : ℕ} {a : Weights} {r S b x w c τ : ℝ}

theorem heavy_positive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A V : Op E} {z g : ℝ}
    (hA : IsSelfAdjoint A) (hg : 0 ≤ g) (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hr : 0 < r) (hr' : r ≤ 1/4) (hb : |b/r| ≤ S) (hs : 12*r*S^2 ≤ w)
    (h : Upper (A + (b/r) • V) (z+increment (b/r)+S^2)) :
    Lower (clip hA (z+x) w - insertOp V g b) (w/2) := by
  intro v
  have hh := h v
  rw [form_add,form_smul] at hh
  have hi := clip_gap hA (z+x) w v
  rw [form_gap] at hi
  have hd := clip_width hA (z+x) w v
  have ht : increment (b/r) ≤ 2*S^2 := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hu
    linarith [increment_le (b/r)]
  have he : b*form V v ≤ r*(form (clip hA (z+x) w) v + 3*S^2*‖v‖^2) := by
    rw [show b*form V v = r*((b/r)*form V v) by field_simp]
    apply mul_le_mul_of_nonneg_left _ hr.le
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖),mul_nonneg hx (sq_nonneg ‖v‖)]
  have hd' := le_trans (mul_nonneg hw (sq_nonneg ‖v‖)) hd
  rw [form_sub,insertOp,form_sub,form_smul,form_smul,form_one]
  linarith [mul_le_mul_of_nonneg_right hr' hd',mul_le_mul_of_nonneg_right hs (sq_nonneg ‖v‖),
    mul_nonneg (beta_nonneg hg b) (sq_nonneg ‖v‖)]

theorem positive_of_heavy (hw : 0 < w) (hx : w ≤ x) (hr : 0 < r) (hr' : r ≤ 1/4)
    (hu : |a n| ≤ r*S) (hs : 12*r*S^2 ≤ w)
    (h : ∀ y : ℝ, |y| ≤ S → HeavyBound a n y (S^2)) : PositiveStep a n x w := by
  intro b hb
  have hb' : |b/r| ≤ S := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,mul_comm]
    exact hb.trans hu
  have hx' := hw.trans_le hx
  filter_upwards [h _ hb'] with t ht i
  have ha : IsSelfAdjoint (prior (pathOp a n) t i) := pathOp_sa _ _ _ _
  exact heavy_positive ha (walkGreen_bounds a n hx').1 hw.le hx'.le hr hr' hb' hs (ht i)

theorem scalar_gain (hp : Path k s a) (hk : 64 ≤ k) (hm : Mixing c) (hc : 0 < c)
    (ht : ShortTest k) (hB : Budget k 14 c 4 τ) (hw : startWidth k ≤ w)
    (hs : s ≤ n) (hn : n ≤ s+k)
    (hb : ∀ m, s ≤ m → m < s+k → ∀ x, 2*w ≤ x → x ≤ total k τ w → PositiveStep a m x w) :
    WalkBound a n (total k τ w) := by
  have hk' : 2 ≤ k := by omega
  have hw' := (startWidth_pos hk').trans_le hw
  refine hp.gain hk' hw hc hB (hp.seed hk ht) ?_ hs hn
  intro m h₁ h₂ x hx hx'
  exact scalar_step hm ((hp.weights m h₁).le.trans (light_small hk)) hw' (by linarith)
    (toll_pos hk' hw') (hb _ h₁ h₂ _ hx hx')

end
end FixedCayley
