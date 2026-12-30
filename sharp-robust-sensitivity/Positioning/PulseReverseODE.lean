import Positioning.PulseReverseCoeffs
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Pulse.Rev
open Finset
noncomputable section

def jSq (j : ℕ) : ℝ := ((j:ℝ)+1)^2

def wave (r j : ℕ) (t : ℝ) : ℝ := c r (j+1) * Real.exp (-(jSq j) * t)

def E (r : ℕ) (t : ℝ) : ℝ := 1 + 2 * ∑ j ∈ range r, wave r j t

@[simp] theorem E_zero (t : ℝ) : E 0 t = 1 := by simp [E]

theorem E_init (r : ℕ) (hr : 0 < r) : E r 0 = 0 := by
  simpa [E, wave] using c_sum r hr

theorem wave_deriv (r j : ℕ) (t : ℝ) :
    HasDerivAt (wave r j) (- jSq j * wave r j t) t := by
  have hh := ((((hasDerivAt_id' t).const_mul (-jSq j)).exp).const_mul (c r (j+1)))
  unfold wave
  convert hh using 1
  ring

theorem E_deriv (r : ℕ) (t : ℝ) :
    HasDerivAt (E (r+1)) (jSq r * (E r t - E (r+1) t)) t := by
  have hh := ((HasDerivAt.fun_sum (u:=range (r+1)) (fun j _ => wave_deriv (r+1) j t)).const_mul 2).const_add 1
  have he (j : ℕ) (hj : j ∈ range r) :
      -jSq j * wave (r+1) j t = jSq r * (wave r j t - wave (r+1) j t) := by
    have hc := c_prev (show j+1 ≤ r from mem_range.mp hj)
    push_cast at hc
    unfold wave jSq
    linear_combination Real.exp (-((j:ℝ)+1)^2 * t) * hc
  change HasDerivAt (E (r+1)) _ _ at hh
  convert hh using 1
  unfold E
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_congr rfl he]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

theorem at_zero_le {g d : ℝ → ℝ} (hd : ∀ t, HasDerivAt g (d t) t)
    (hp : ∀ t, 0 ≤ t → 0 ≤ d t) {t : ℝ} (ht : 0 ≤ t) : g 0 ≤ g t := by
  have hc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (D:=Set.Ici (0:ℝ)) (f':=d)
    (convex_Ici _) hc.continuousOn (fun x _ => (hd x).hasDerivWithinAt)
    (fun x hx => hp x (interior_subset hx))
  exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht

theorem ode_positive {g f : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hg : 0 ≤ g 0) (hd : ∀ t, HasDerivAt g (a * (f t - g t)) t)
    (hf : ∀ t, 0 ≤ t → 0 ≤ f t) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  have hh (u : ℝ) :
      HasDerivAt (fun z => Real.exp (a*z) * g z) (Real.exp (a*u)*a*f u) u := by
    convert (((hasDerivAt_id' u).const_mul a).exp).fun_mul (hd u) using 1
    ring
  have h := at_zero_le hh (fun x hx =>
    mul_nonneg (mul_nonneg (Real.exp_pos _).le ha) (hf x hx)) ht
  simp only [mul_zero, Real.exp_zero, one_mul] at h
  exact nonneg_of_mul_nonneg_right (hg.trans h) (Real.exp_pos _)

theorem E_range (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ E r t ∧ E r t ≤ 1 := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have ha : 0 ≤ jSq r := sq_nonneg _
    have hz := E_init (r+1) (by omega)
    refine ⟨ode_positive (g:=E (r+1)) (f:=E r) ha (le_of_eq hz.symm)
      (E_deriv r) (fun _ hx => (ih hx).1) ht, ?_⟩
    apply sub_nonneg.mp
    apply ode_positive (g:=fun t => 1-E (r+1) t) (f:=fun t => 1-E r t) ha (by simp [hz])
      _ (fun _ hx => sub_nonneg.mpr (ih hx).2) ht
    intro x
    convert (E_deriv r x).const_sub 1 using 1
    ring

theorem E_bound (r : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    E r t ≤ (r.factorial:ℝ) * t^r := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    have hd (x : ℝ) :=
      ((hasDerivAt_pow (r+1) x).const_mul ((r+1).factorial:ℝ)).fun_sub (E_deriv r x)
    have h := at_zero_le hd (fun x hx => by
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, jSq]
      have hp := sub_le_self (E r x) (E_range (r+1) hx).1
      have hh := mul_le_mul_of_nonneg_left (hp.trans (ih hx)) (sq_nonneg ((r:ℝ)+1))
      linarith) ht
    simpa [E_init (r+1) (by omega), sub_nonneg] using h

end
end Pulse.Rev

