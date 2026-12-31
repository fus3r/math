import Positioning.Multiplicity.Channel
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! A contraction iteration giving a square root on real Hilbert space.
This avoids assuming a spectral decomposition in the prime limit. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


def major : ℕ → ℝ
  | 0 => 0
  | n+1 => (1 + major n * major n)/2

theorem major_mono : Monotone major := by
  apply monotone_nat_of_le_succ
  intro n
  rw [major]
  nlinarith [sq_nonneg (major n - 1)]

theorem major_le (n : ℕ) : major n ≤ 1 := by
  induction n with
  | zero => simp [major]
  | succ n ih =>
    have hp : 0 ≤ major n := major_mono (Nat.zero_le n)
    rw [major]
    nlinarith

variable {V : Type} [NormedRing V] [NormedSpace ℝ V]

def run (A : V) : ℕ → V
  | 0 => 0
  | n+1 => (1/2:ℝ) • (A + run A n * run A n)

theorem half (v : V) : ‖(1/2:ℝ) • v‖ = ‖v‖/2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  ring

variable {A : V} (ha : ‖A‖ ≤ 1)
include ha

theorem run_le (n : ℕ) : ‖run A n‖ ≤ major n := by
  induction n with
  | zero => simp [run,major]
  | succ n ih =>
    rw [run,half,major]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact (norm_add_le _ _).trans (add_le_add ha ((norm_mul_le _ _).trans
      (mul_self_le_mul_self (norm_nonneg _) ih)))

theorem run_step (n : ℕ) : ‖run A (n+1) - run A n‖ ≤ major (n+1) - major n := by
  induction n with
  | zero => simpa only [run,major,sub_zero] using run_le ha 1
  | succ n ih =>
    let x := run A (n+1)
    let y := run A n
    have hc : ‖x*x-y*y‖ ≤ (major (n+1)-major n) * major (n+1) +
        major n * (major (n+1)-major n) := by
      rw [show x*x-y*y = (x-y)*x+y*(x-y) by rw [sub_mul,mul_sub]; abel]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans ?_))
      · exact mul_le_mul ih (run_le ha _) (norm_nonneg _) (sub_nonneg.mpr (major_mono (Nat.le_succ _)))
      · exact mul_le_mul (run_le ha _) ih (norm_nonneg _) ((norm_nonneg _).trans (run_le ha _))
    have he : run A (n+1+1) - run A (n+1) = (1/2:ℝ) • (x*x-y*y) := by
      change (1/2:ℝ) • (A+x*x) - (1/2:ℝ) • (A+y*y) = _
      rw [← smul_sub,add_sub_add_left_eq_sub]
    rw [he,half]
    have hn : major (n+1) = (1 + major n * major n)/2 := rfl
    conv_rhs => lhs; rw [major]
    linarith

theorem run_diff {m n : ℕ} (hm : m ≤ n) : dist (run A n) (run A m) ≤ major n - major m := by
  induction n,hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have hh := dist_triangle (run A (n+1)) (run A n) (run A m)
    rw [dist_eq_norm (run A (n+1)) (run A n)] at hh
    linarith [run_step ha n]

theorem converges [CompleteSpace V] : ∃ B, Tendsto (run A) atTop (𝓝 B) := by
  have hc := (tendsto_atTop_ciSup major_mono (show BddAbove (Set.range major) from
    ⟨1,by rintro _ ⟨n,rfl⟩; exact major_le n⟩)).cauchySeq
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have he (a b : ℕ) (h : b ≤ a) : dist (run A a) (run A b) ≤ dist (major a) (major b) := by
    rw [Real.dist_eq]
    exact (run_diff ha h).trans (le_abs_self _)
  rcases le_total n m with h | h
  · exact (he _ _ h).trans_lt (hN m hm n hn)
  · rw [dist_comm]; exact (he _ _ h).trans_lt (hN n hn m hm)

end
end Multiplicity.Cutoff

