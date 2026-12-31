import Positioning.Differences.Exceptional
import Positioning.LocalMix.Difference

/-!
Scalar cancellation by repeated differencing. The parameter space
can have any finite dimension over the prime field. No polynomial
charts for subgroups are required.
-/
namespace Multiplicity.Differences
open Finset ZMod AddChar
open scoped BigOperators Classical ComplexConjugate
noncomputable section

variable {W : Type*} [AddCommGroup W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
open Layers

variable [Fintype W]

def amplitude (f : W → ZMod p) := 𝔼 x, stdAddChar (f x)

omit [Module (ZMod p) W] in
theorem amplitude_bound (f : W → ZMod p) : ‖amplitude f‖ ≤ 1 :=
  (LocalMix.norm_avg _).trans_eq (by simp [norm_apply])

omit [Module (ZMod p) W] in
theorem square (f : W → ZMod p) :
    ‖amplitude f‖^2 ≤ 𝔼 h, ‖amplitude (delta h f)‖ := by
  have he (x : W) : (𝔼 h, stdAddChar (f (x+h))) = amplitude f :=
    Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  have hh : (𝔼 h, amplitude (delta h f)) = ((‖amplitude f‖^2:ℝ):ℂ) := by
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    change (𝔼 h, 𝔼 x, stdAddChar (f (x+h) - f x)) = _
    rw [expect_comm]
    simp only [sub_eq_add_neg,map_add_eq_mul,map_neg_eq_conj,← expect_mul,he,
      ← mul_expect,LocalMix.avg_conj]
    rfl
  have hu := LocalMix.norm_avg (fun h => amplitude (delta h f))
  rwa [hh,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hu

omit [Module (ZMod p) W] in
theorem linear_cancel {f : W → ZMod p} (hf : ¬ Flat f) (h : ∀ a, Flat (delta a f)) :
    amplitude f = 0 := by
  unfold Flat at hf
  push Not at hf
  obtain ⟨x,y,hxy⟩ := hf
  have he (b : W) : f (b+(x-y)) = f x - f y + f b := by
    have hu := h (x-y) b y
    simp only [delta,add_sub_cancel] at hu
    exact sub_eq_iff_eq_add.mp (by simpa only [add_sub_cancel] using hu)
  have ht : (𝔼 b, stdAddChar (f (b+(x-y)))) = amplitude f :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
  simp only [he,map_add_eq_mul,← mul_expect] at ht
  by_contra hn
  apply injective_stdAddChar.ne (sub_ne_zero.mpr hxy)
  rw [map_zero_eq_one]
  exact mul_right_cancel₀ hn (ht.trans (one_mul _).symm)

def cost (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => Real.sqrt (cost p n + 1/p)

theorem cost_pos (p d : ℕ) : 0 ≤ cost p d := by
  cases d <;> simp [cost,Real.sqrt_nonneg]

theorem cancel {d : ℕ} {f : W → ZMod p} (hf : ¬ Flat f) (h : Vanish d f) :
    ‖amplitude f‖ ≤ cost p d := by
  induction d generalizing f with
  | zero => exact (hf (fun x y => (h x).trans (h y).symm)).elim
  | succ d ih =>
    by_cases hh : ∀ a, Flat (delta a f)
    · rw [linear_cancel hf hh,norm_zero]
      exact cost_pos _ _
    push Not at hh
    obtain ⟨a,ha⟩ := hh
    apply Real.le_sqrt_of_sq_le
    refine (square f).trans ?_
    have ht (b : W) : ‖amplitude (delta b f)‖ ≤ cost p d + flag (Flat (delta b f)) := by
      by_cases hb : Flat (delta b f)
      · rw [flag_true hb]
        exact (amplitude_bound _).trans (le_add_of_nonneg_left (cost_pos _ _))
      · rw [flag_false hb,add_zero]
        exact ih hb (h.step b)
    refine (expect_le_expect (fun b _ => ht b)).trans ?_
    rw [expect_add_distrib,Fintype.expect_const]
    exact add_le_add_right (exceptional_bound f ha) _

end
end Multiplicity.Differences
