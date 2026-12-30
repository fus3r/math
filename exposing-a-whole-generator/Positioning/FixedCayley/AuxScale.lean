import Positioning.FixedCayley.Sharp

/-! Scales for the auxiliary walk. The variance term costs an inverse
square root of the width. We keep its exponent strictly smaller than
the exponent needed to pay it from the per-step deterministic drift. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

def unitSize (k : ℕ) := mag k (-1/2)
def auxWidth (k : ℕ) := mag k (-53/1000)
def auxCap (k : ℕ) := mag k (81/10000)
def drift (k : ℕ) := auxWidth k / (k:ℝ)
def auxLevel (k n : ℕ) := barrier k n + auxWidth k + n * drift k

structure AuxScale (N L v w : ℝ) : Prop where
  npos : 0 < N
  cap : 1 ≤ L
  vpos : 0 < v
  wpos : 0 < w
  small : w ≤ 1
  room : 64*N ≤ w
  contraction : v*L^2 ≤ 1
  norm : 6*v*L ≤ 1
  edge : (6*v*L)^2 ≤ w
  variance : 2*N^2+8*v^2*L^2*(√w)⁻¹ ≤ w
  error : 1000000*N*L^4 ≤ w^3

variable {N L v w : ℝ} {k n : ℕ}
namespace AuxScale
variable (h : AuxScale N L v w)
include h
theorem lpos : 0 < L := by linarith [h.cap]
theorem nsmall : N ≤ 1 := by linarith [h.room,h.small]
theorem vsmall : v ≤ 1 := by
  have he : 1 ≤ L^2 := one_le_pow₀ h.cap
  linarith [mul_le_mul_of_nonneg_left he h.vpos.le,h.contraction]
end AuxScale

theorem unitSize_sq (_hk : 2 ≤ k) : unitSize k ^ 2 = 1/(k:ℝ) := by
  rw [unitSize,mag_pow,show (-1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num,← mag_inv,mag_one,← one_div]

theorem drift_eq (hk : 2 ≤ k) : drift k = auxWidth k * unitSize k^2 := by
  rw [unitSize_sq hk,drift,mul_one_div]

theorem auxWidth_sqrt (k : ℕ) : (√(auxWidth k))⁻¹ = mag k (53/2000) := by
  rw [auxWidth,mag,sqrt_eq_rpow,← rpow_mul (Nat.cast_nonneg _),
    ← rpow_neg (Nat.cast_nonneg _)]
  unfold mag
  norm_num

theorem eventual_auxScale :
    ∀ᶠ k in atTop, AuxScale (unitSize k) (auxCap k) (curvatureWeight k) (auxWidth k) := by
  filter_upwards [eventually_ge_atTop 2,
    mag_escape 64 (by norm_num : (-1/2:ℝ) < -53/1000),
    mag_escape 6 (by norm_num : (-12/250:ℝ)+81/10000 < 0),
    mag_escape 36 (by norm_num : ((-12/250:ℝ)+81/10000)*2 < -53/1000),
    mag_escape 4 (by norm_num : (-1/2:ℝ)*2 < -53/1000),
    mag_escape 16 (by norm_num :
      (-12/250:ℝ)*2+(81/10000)*2+53/2000 < -53/1000),
    mag_escape 1000000 (by norm_num : (-1/2:ℝ)+81/10000*4 < (-53/1000)*3)]
    with k hk h₀ h₁ h₂ h₃ h₄ h₅
  have hl : 1 ≤ auxCap k := (mag_zero k).symm.le.trans (mag_mono hk (by norm_num : (0:ℝ) ≤ 81/10000))
  have hs : auxWidth k ≤ 1 := (mag_mono hk (by norm_num : (-53/1000:ℝ) ≤ 0)).trans_eq (mag_zero k)
  refine ⟨mag_pos hk _,hl,mag_pos hk _,mag_pos hk _,hs,h₀,?_,?_,?_,?_,?_⟩
  · unfold curvatureWeight auxCap
    rw [mag_pow,mag_mul hk]
    exact (mag_mono hk (show _ ≤ 0 by norm_num)).trans_eq (mag_zero _)
  · unfold curvatureWeight auxCap
    rw [mul_assoc,mag_mul hk]
    rwa [mag_zero] at h₁
  · unfold curvatureWeight auxCap
    rw [mul_assoc,mag_mul hk,mul_pow,mag_pow,Nat.cast_ofNat]
    rw [show (6:ℝ)^2 = 36 by norm_num]
    exact h₂
  · rw [auxWidth_sqrt]
    unfold unitSize curvatureWeight auxCap auxWidth
    rw [mag_pow,mag_pow,mag_pow, mul_assoc (8:ℝ),mul_assoc (8:ℝ),mag_mul hk,mag_mul hk]
    push_cast
    linarith
  · unfold unitSize auxCap auxWidth
    rw [mul_assoc,mag_pow,mag_pow,mag_mul hk]
    push_cast
    exact h₅

end
end FixedCayley
