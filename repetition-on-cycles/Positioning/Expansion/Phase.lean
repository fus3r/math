import Positioning.Expansion.Transport

/-! A small nonzero phase grows by more than a factor two under
quadrupling. Using chord distances avoids any choice of argument
for a complex number on the unit circle. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {p : ℕ} [Fact p.Prime]

@[simp] theorem gap_zero : gap (0 : ZMod p) = 0 := by simp [gap]

theorem gap_le (u : ZMod p) : gap u ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_apply,norm_one]
  norm_num

theorem gap_pos {u : ZMod p} (h : u ≠ 0) : 0 < gap u := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rw [← map_zero_eq_one (stdAddChar (N := p))]
    exact injective_stdAddChar.ne h))

theorem gap_triangle (u v : ZMod p) : gap u ≤ gap (v+u) + gap v := by
  have he : ‖stdAddChar (v+u) - stdAddChar v‖ = gap u := by
    rw [map_add_eq_mul,← mul_sub_one,Complex.norm_mul,norm_apply,one_mul]
    rfl
  rw [← he]
  simpa only [sub_sub_sub_cancel_right,gap] using
    norm_sub_le (stdAddChar (v+u) - 1) (stdAddChar v - 1)

theorem double_gap (u : ZMod p) :
    gap u * (2-gap u) ≤ gap (u+u) ∧ gap (u+u) ≤ gap u * 2 := by
  let z := stdAddChar u
  have he : gap (u+u) = gap u * ‖z+1‖ := by
    rw [gap,map_add_eq_mul,show stdAddChar u * stdAddChar u - 1 = (z-1)*(z+1) by
      unfold z; ring,Complex.norm_mul]
    rfl
  rw [he]
  have hn : 0 ≤ gap u := norm_nonneg _
  constructor
  · apply mul_le_mul_of_nonneg_left _ hn
    have hh := norm_sub_norm_le (2:ℂ) (z+1)
    rw [Complex.norm_ofNat,show (2:ℂ)-(z+1) = -(z-1) by ring,norm_neg] at hh
    change 2 - ‖z-1‖ ≤ _
    linarith
  apply mul_le_mul_of_nonneg_left _ hn
  simpa [z,norm_apply,one_add_one_eq_two] using norm_add_le z (1:ℂ)

theorem gap_four {u : ZMod p} (h : 0 < gap u) (hs : gap u ≤ 1/4) :
    2 * gap u < gap ((4:ℕ) • u) := by
  rw [show (4:ℕ) • u = (u+u)+(u+u) by rw [show 4 = 2*2 by rfl,mul_smul,two_nsmul,two_nsmul]]
  have ha : 3/2 * gap u ≤ gap (u+u) := by nlinarith [(double_gap u).1]
  have hb : gap (u+u) ≤ 1/2 := by linarith [(double_gap u).2]
  have hc : 3/2 * gap (u+u) ≤ gap ((u+u)+(u+u)) := by nlinarith [(double_gap (u+u)).1]
  linarith

theorem four_ne {u : ZMod p} (h : u ≠ 0) (hp : 4 < p) : (4:ℕ) • u ≠ 0 := by
  rw [nsmul_eq_mul]
  exact mul_ne_zero (Words.char_ok hp 4 (by decide) le_rfl) h

end
end Multiplicity.Expansion

