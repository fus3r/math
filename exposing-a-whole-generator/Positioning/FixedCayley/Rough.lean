import Positioning.FixedCayley.Interpolation
import Positioning.FixedCayley.Scale

/-! A fixed finite iteration of the heavy-letter bound. Each fixed
stage can have its own degree threshold, independently of the prime. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n s j k : ℕ} {a : Weights} {c : ℝ}

def loss : ℝ := 1/100000

def exponent : ℕ → ℝ
  | 0 => 2/5
  | j+1 => (1 + exponent j)/2 - 2*loss

theorem exponent_bounds (j : ℕ) : 0 < exponent j ∧ exponent j < 1 := by
  induction j with
  | zero => norm_num [exponent]
  | succ j ih => rw [exponent,loss]; constructor <;> linarith [ih.1,ih.2]

def Stage (k j : ℕ) : Prop :=
  ∀ s a, Path k s a → s+j ≤ k → mass a s + (j:ℝ)/1024 ≤ 1/8 →
    ∀ n, s ≤ n → n ≤ s+k → WalkBound a n (mag k (-exponent j))

def Ready (k : ℕ) (c : ℝ) : Prop :=
  64 ≤ k ∧ ShortTest k ∧ Nonempty (Budget k 14 c 4 loss)

theorem eventually_ready (ht : Short) (hc : 0 < c) : ∀ᶠ k in atTop, Ready k c := by
  filter_upwards [eventually_ge_atTop 64,ht,budgets
    (by norm_num [loss] : 0 < loss) (by norm_num : (0:ℝ) < 14) hc (by norm_num : (0:ℝ) < 4)]
    with k hk hs hb
  exact ⟨hk,hs,hb⟩

theorem stage_base (hm : Mixing c) (hc : 0 < c) (ht : Short) :
    ∀ᶠ k in atTop, Stage k 0 := by
  filter_upwards [eventually_ready ht hc,mag_escape 4
    (by norm_num : (-1/2:ℝ) < -9/20)] with k h h₀
  obtain ⟨hk,hs,⟨U⟩⟩ := h
  have hk' : 2 ≤ k := by omega
  have hw : startWidth k ≤ mag k (-9/20) := mag_mono hk' (by norm_num : (-2:ℝ) ≤ -9/20)
  intro s a hp _ _ n h₁ h₂
  apply WalkBound.mono (δ := total k loss (mag k (-9/20)))
  · apply scalar_gain hp hk hm hc hs U hw h₁ h₂
    intro m hs _ x hx _
    have hw' := (startWidth_pos hk').trans_le hw
    apply simple_positive _ _ hw' (by linarith)
    rw [hp.weights _ hs]
    linarith [light_mag (k := k) (by omega)]
  · rw [total_mag hk',exponent]
    exact mag_mono hk' (by norm_num [loss])

theorem Stage.heavy (h : Stage k j) (hp : Path k s a) (hj : s+(j+1) ≤ k)
    (hc : mass a s + ↑(j+1:ℕ)/1024 ≤ 1/8) (hn : s ≤ n) (hn' : n ≤ s+k)
    {y : ℝ} (hy : |y| ≤ 1/1024) : HeavyBound a n y (mag k (-exponent j)) := by
  apply heavy_bound
  rw [Nat.cast_succ] at hc
  refine h (s+1) _ (hp.prepend (by omega) ?_) (by omega) ?_ (n+1) (by omega) (by omega)
  · linarith [Nat.cast_nonneg (α := ℝ) j]
  · rw [prepend_mass]; linarith

theorem stage_succ (hm : Mixing c) (hc : 0 < c) (ht : Short)
    (ih : ∀ᶠ k in atTop, Stage k j) : ∀ᶠ k in atTop, Stage k (j+1) := by
  let d := exponent j
  have hd : 0 < d := (exponent_bounds _).1
  have hd' : d < 1 := (exponent_bounds _).2
  filter_upwards [ih,eventually_ready ht hc,
    mag_small (by linarith : -d/2 < 0) (by norm_num : (0:ℝ) < 1/1024),
    mag_small (by linarith : (d-1)/2 < 0) (by norm_num : (0:ℝ) < 1/4),
    mag_escape 12 (by unfold loss; linarith : -(1+d)/2 < -(1+d)/2+loss)]
    with k hprev h hS hr' hesc
  obtain ⟨hk,hs,⟨U⟩⟩ := h
  have hk' : 2 ≤ k := by omega
  let S := mag k (-d/2)
  let r := mag k ((d-1)/2)
  let w := mag k (-(1+d)/2+loss)
  have hw : startWidth k ≤ w := mag_mono hk' (by unfold loss;linarith : (-2:ℝ) ≤ -(1+d)/2+loss)
  have hw' := (startWidth_pos hk').trans_le hw
  have he : S^2 = mag k (-exponent j) := by
    unfold S
    rw [mag_pow,show -d/2*↑(2:ℕ) = -exponent j by unfold d;norm_num]
  have hu : light k ≤ r*S := by
    unfold r S
    rw [mag_mul hk',show (d-1)/2+-d/2 = -1/2 by ring]
    exact light_mag (by omega)
  have hdw : 12*r*S^2 ≤ w := by
    rw [mul_assoc,he]
    change 12*(mag k ((d-1)/2) * mag k (-d)) ≤ _
    rw [mag_mul hk',show (d-1)/2+-d = -(1+d)/2 by ring]
    exact hesc
  intro s a hp hj hcap n hn hn'
  apply WalkBound.mono (δ := total k loss w)
  · apply scalar_gain hp hk hm hc hs U hw hn hn'
    intro m h₁ h₂ x hx _
    apply positive_of_heavy hw' (by linarith) (mag_pos hk' _) hr'
      ((hp.weights _ h₁).le.trans hu) hdw
    intro y hy
    rw [he]
    exact hprev.heavy hp hj hcap h₁ h₂.le (hy.trans hS)
  · unfold w
    rw [total_mag hk',exponent]
    exact mag_mono hk' (by unfold d; linarith)

theorem stages (hm : Mixing c) (hc : 0 < c) (ht : Short) (j : ℕ) :
    ∀ᶠ k in atTop, Stage k j := by
  induction j with
  | zero => exact stage_base hm hc ht
  | succ _ ih => exact stage_succ hm hc ht ih

end
end FixedCayley
