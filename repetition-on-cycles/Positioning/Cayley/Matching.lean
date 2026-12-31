import Positioning.Cayley.Control

/-! The matching table corollary of multiplicity.tex. The mixing distribution
is exhibited explicitly, using one uniform point and two independent draws. -/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X I C : Type*} [Fintype X] [Fintype I] [Fintype C]

omit [Fintype C] in
theorem Resampler.sum (P : Resampler X) (s : Finset C) (f : C → X → ℝ) :
    P.avg (∑ a ∈ s, f a) = ∑ a ∈ s, P.avg (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, P.add, ih]

variable (color : X → C)

open scoped Classical in
def channel (a : C) := ind (univ.filter fun x => color x = a)

def freq (a : C) := 𝔼 x, channel color a x

def table (e : X → X) (a b : C) := pair (channel color a) (channel color b ∘ e)

def tv (A B : C → C → ℝ) := (∑ a, ∑ b, |A a b - B a b|) / 2

def trace (A : C → C → ℝ) := ∑ a, A a a

def IsMixture (X : Type*) [Fintype X] (p : C → ℝ) (B : C → C → ℝ) : Prop :=
  ∃ q : C → X → ℝ,
    (∀ a x, 0 ≤ q a x) ∧ (∀ x, ∑ a, q a x = 1) ∧
    (∀ a, (𝔼 x, q a x) = p a) ∧
    (∀ a b, B a b = 𝔼 x, q a x * q b x)

theorem channel_sum : ∑ a, channel color a = 1 := by
  classical
  ext x
  simp [channel, ind]

omit [Fintype C] in
theorem freq_nonneg (a : C) : 0 ≤ freq color a :=
  expect_nonneg fun x _ => ind_nonneg _ x

omit [Fintype C] in
theorem channel_norm (a : C) : pair (channel color a) (channel color a) = freq color a := by
  simp [channel, freq]

variable [Nonempty X]

theorem freq_sum : ∑ a, freq color a = 1 := by
  unfold freq
  rw [← expect_sum_comm]
  have h (x) : ∑ a, channel color a x = 1 := by
    simpa using congrFun (channel_sum color) x
  simp_rw [h, Fintype.expect_const]

theorem freq_sqrt : (∑ a, Real.sqrt (freq color a))^2 ≤ (Fintype.card C : ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1:ℝ))
    (fun a => Real.sqrt (freq color a))
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    fun a => Real.sq_sqrt (freq_nonneg color a), freq_sum] using h

def mixing (P : Resampler X) (a b : C) : ℝ :=
  pair (P.avg (channel color a)) (P.avg (channel color b))

omit [Nonempty X] in
theorem mixing_law (P : Resampler X) : IsMixture X (freq color) (mixing color P) := by
  refine ⟨fun a => P.avg (channel color a), fun a => P.nonneg (fun x => ind_nonneg _ x),
    ?_, fun _ => P.mean _, fun _ _ => rfl⟩
  intro x
  have h := P.sum univ (channel color)
  rw [channel_sum, P.one] at h
  simpa using congrFun h.symm x

omit [Fintype C] in
theorem mixing_diagonal (P : Resampler X) (a : C) :
    freq color a ^ 2 ≤ mixing color P a a := by
  unfold freq mixing pair
  rw [← P.mean (channel color a)]
  simpa only [sq] using mean_sq (P.avg (channel color a))

variable {step : I → X → X} {P : I → Resampler X} {Δ : ℝ}

theorem Controls.mono_deficit (ctrl : Controls step P Δ) (hd : 0 ≤ Δ) :
    (𝔼 i, max ((∑ a, freq color a ^ 2) - trace (table color (step i))) 0) ≤ Δ := by
  let w (i : I) : ℝ := if trace (table color (step i)) < ∑ a, freq color a ^ 2 then 1 else 0
  have h0 i : 0 ≤ w i := by unfold w; split <;> simp
  have h1 i : w i ≤ 1 := by unfold w; split <;> simp
  have h (i) : max ((∑ a, freq color a ^ 2) - trace (table color (step i))) 0 =
      ∑ a, w i * (freq color a ^ 2 - table color (step i) a a) := by
    rw [← mul_sum, sum_sub_distrib]
    unfold w trace
    split
    · rw [max_eq_left (sub_nonneg.mpr (le_of_lt ‹_›)), one_mul]
    · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt ‹_›)), zero_mul]
  simp_rw [h, expect_sum_comm]
  have total : ∑ a, Δ * freq color a = Δ := by rw [← mul_sum, freq_sum, mul_one]
  refine le_trans (sum_le_sum fun a _ => ?_) total.le
  calc
    _ ≤ 𝔼 i, w i * (mixing color (P i) a a - table color (step i) a a) :=
      expect_le_expect fun i _ => mul_le_mul_of_nonneg_left
        (sub_le_sub (mixing_diagonal color (P i) a) le_rfl) (h0 i)
    _ ≤ Δ * freq color a := by
      have ha := (abs_le.mp (ctrl.diagonal hd w h0 h1 (channel color a))).1
      rw [channel_norm] at ha
      simp only [mixing, table, ← neg_sub (pair (channel color a) _), mul_neg, expect_neg_distrib]
      exact neg_le.mpr ha

omit [Nonempty X] in
theorem Controls.tv_bound (ctrl : Controls step P Δ) (hd : 0 ≤ Δ) :
    (𝔼 i, tv (table color (step i)) (mixing color (P i))) ≤
      Δ * (∑ a, Real.sqrt (freq color a))^2 := by
  unfold tv
  rw [← expect_div, expect_sum_comm, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  simp_rw [expect_sum_comm]
  calc
    _ ≤ ∑ a, ∑ b, 2 * (Δ * Real.sqrt (freq color a) * Real.sqrt (freq color b)) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      simpa only [channel_norm, table, mixing] using
        ctrl.absolute hd (channel color a) (channel color b)
    _ = _ := by simp_rw [← mul_sum, ← sum_mul, ← mul_sum]; ring

/-- Finite version of the joint law corollary. All colourings and all
numbers of colours use the same error parameter. -/
theorem Controls.jointLaw (ctrl : Controls step P Δ) (hd : 0 ≤ Δ) :
    ∃ B : I → C → C → ℝ, (∀ i, IsMixture X (freq color) (B i)) ∧
      (𝔼 i, max ((∑ a, freq color a ^ 2) - trace (table color (step i))) 0) ≤ Δ ∧
      (𝔼 i, tv (table color (step i)) (B i)) ≤ Δ * (∑ a, Real.sqrt (freq color a))^2 ∧
      Δ * (∑ a, Real.sqrt (freq color a))^2 ≤ (Fintype.card C : ℝ) * Δ := by
  refine ⟨fun i => mixing color (P i), fun i => mixing_law color (P i),
    ctrl.mono_deficit color hd, ctrl.tv_bound color hd, ?_⟩
  rw [mul_comm _ Δ]
  exact mul_le_mul_of_nonneg_left (freq_sqrt color) hd

end
end Cayley
