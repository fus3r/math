import Positioning.Differences.Cancellation
import Positioning.Differences.Degree

/-! A dimension-free zero test, used only with degree fixed before the
prime tends to infinity. -/
namespace Multiplicity.Differences
open Finset ZMod AddChar
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {W : Type*} [AddCommGroup W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
open Layers

theorem flag_mean (a : ZMod p) :
    (flag (a = 0):ℂ) = 𝔼 b, stdAddChar (a*b) := by
  by_cases ha : a = 0
  · simp [ha]
  rw [flag_false ha,Complex.ofReal_zero,Fintype.expect_eq_sum_div_card,
    show ∑ b, stdAddChar (a*b) = 0 from sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p ha),
    zero_div]

def failure (p d : ℕ) := cost p (d+1) + 1/p

theorem roots [Fintype W] {d : ℕ} {f : W → ZMod p} (h : Degree d f)
    (hx : ∃ x, f x ≠ 0) : (𝔼 y, flag (f y = 0)) ≤ failure p d := by
  by_cases hf : Flat f
  · obtain ⟨x,hx⟩ := hx
    have hh (y) : f y ≠ 0 := (hf y x).trans_ne hx
    simp only [flag_false (hh _),Fintype.expect_const]
    exact add_nonneg (cost_pos _ _) (by positivity)
  have he (b : ZMod p) :
      ‖amplitude (fun x => f x*b)‖ ≤ cost p (d+1) + flag (b = 0) := by
    by_cases hb : b = 0
    · rw [flag_true hb]
      exact (amplitude_bound _).trans (le_add_of_nonneg_left (cost_pos _ _))
    rw [flag_false hb,add_zero]
    apply cancel _ (h.scale_right b)
    exact fun ht => hf fun x y => mul_right_cancel₀ hb (ht x y)
  have hu : ((𝔼 y, flag (f y = 0)):ℝ) ≤ ‖((𝔼 y, flag (f y = 0)):ℂ)‖ := by
    rw [← Complex.ofReal_expect,Complex.norm_real,Real.norm_eq_abs]
    exact le_abs_self _
  refine hu.trans ?_
  simp only [flag_mean]
  rw [expect_comm]
  refine (LocalMix.norm_avg _).trans ((expect_le_expect (fun b _ => he b)).trans ?_)
  rw [expect_add_distrib,Fintype.expect_const]
  have hh := unique_flag (fun x : ZMod p => x = 0) (fun _ _ h₁ h₂ => h₁.trans h₂.symm)
  rw [ZMod.card] at hh
  exact add_le_add_right hh _

open Filter Topology

theorem cost_limit {Ω : Type*} {l : Filter Ω} {r : Ω → ℕ}
    (hr : Tendsto r l atTop) (d : ℕ) :
    Tendsto (fun w => cost (r w) d) l (𝓝 0) := by
  induction d with
  | zero => exact tendsto_const_nhds
  | succ d ih =>
    have ht := (tendsto_natCast_atTop_atTop.comp hr).const_div_atTop (1:ℝ)
    simpa only [cost,zero_add,Real.sqrt_zero,Function.comp_apply] using (ih.add ht).sqrt

theorem failure_limit {Ω : Type*} {l : Filter Ω} {r : Ω → ℕ}
    (hr : Tendsto r l atTop) (d : ℕ) :
    Tendsto (fun w => failure (r w) d) l (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop.comp hr).const_div_atTop (1:ℝ)
  simpa only [failure,zero_add,Function.comp_apply] using (cost_limit hr (d+1)).add ht

end
end Multiplicity.Differences
