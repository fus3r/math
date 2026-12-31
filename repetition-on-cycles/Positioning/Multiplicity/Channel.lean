import Positioning.Multiplicity.Walk

/-!
Applying one position of a restricted walk. High-frequency leakage
is controlled by a single dyadic power, using only real inner products.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I : Type*}

def SymmetricOp (T : E → E) : Prop := ∀ u v, ⟪T u,v⟫ = ⟪u,T v⟫

theorem SymmetricOp.pow {T : E → E} (h : SymmetricOp T) (n : ℕ) :
    SymmetricOp T^[n] := by
  induction n with
  | zero => intro u v; rfl
  | succ n ih =>
    intro u v
    rw [Function.iterate_succ_apply',h,ih,Function.iterate_succ_apply]

theorem amplify {T : E → E} (h : SymmetricOp T) {z : E} (hz : 0 < ‖z‖)
    {r : ℝ} (hr : 0 ≤ r) (ht : r * ‖z‖ < ‖T z‖) (m : ℕ) :
    r^(2^m) * ‖z‖ < ‖T^[2^m] z‖ := by
  induction m with
  | zero => simpa
  | succ m ih =>
    have hc := (le_abs_self _).trans (abs_real_inner_le_norm z (T^[2^m] (T^[2^m] z)))
    rw [← h.pow _, real_inner_self_eq_norm_sq] at hc
    have hu := (pow_lt_pow_left₀ ih (by positivity) (show (2:ℕ) ≠ 0 by decide)).trans_le hc
    rw [pow_succ, Nat.mul_two, Function.iterate_add_apply]
    apply lt_of_mul_lt_mul_left _ hz.le
    convert hu using 1
    rw [pow_add]
    ring

/-- A power estimate on one vector suffices for the contraction step. -/
theorem one_step {T : E → E} (hc : ∀ x, ‖T x‖ ≤ ‖x‖) (h : SymmetricOp T)
    {z : E} {r σ : ℝ} (hr : 0 < r) (hσ : 0 ≤ σ) {m : ℕ}
    (ht : ‖T^[2^m] z‖ ≤ r^(2^m) * σ) :
    ‖T z‖ ≤ r * ‖z‖ + σ := by
  by_cases hz : ‖z‖ ≤ σ
  · exact (hc z).trans (hz.trans (le_add_of_nonneg_left (by positivity)))
  have hz' := lt_of_not_ge hz
  have he : ‖T z‖ ≤ r * ‖z‖ := by
    by_contra! h'
    exact (amplify h (hσ.trans_lt hz') hr.le h' m).not_ge
      (ht.trans (mul_le_mul_of_nonneg_left hz'.le (by positivity)))
  exact he.trans (le_add_of_nonneg_right hσ)

structure Channel (G I : Type*) where
  step : I → G
  amp : I → ℝ
  bound : ∀ i, |amp i| ≤ 1

namespace Channel
variable (ρ : Rep G E) (U : Channel G I) [Fintype I]

def op (v : E) := avg fun i => U.amp i • ρ (U.step i)⁻¹ v

theorem contract [Nonempty I] (v : E) : ‖U.op ρ v‖ ≤ ‖v‖ := by
  refine (norm_avg _).trans (expect_bound fun i => ?_)
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (U.bound _)

theorem symmetric (rev : Equiv.Perm I)
    (hs : ∀ i, U.amp i ≠ 0 → U.step (rev i) = (U.step i)⁻¹)
    (ha : ∀ i, U.amp (rev i) = U.amp i) : SymmetricOp (U.op ρ) := by
  intro u v
  rw [op,op,avg_inner,inner_avg]
  refine Fintype.expect_equiv rev _ _ fun i => ?_
  rw [real_inner_smul_left,real_inner_smul_right,ha]
  by_cases h : U.amp i = 0
  · rw [h,zero_mul,zero_mul]
  · rw [shift,hs i h]

theorem op_avg [Fintype B] (f : B → E) :
    U.op ρ (avg f) = avg (fun b => U.op ρ (f b)) := by
  simp only [op,action_avg,← avg_smul]
  rw [avg_comm]

theorem op_smul (t : ℝ) (v : E) : U.op ρ (t • v) = t • U.op ρ v := by
  unfold op
  simp only [map_smul]
  simp_rw [smul_comm _ t]
  simp only [avg_smul]

theorem pow_avg [Fintype B] (f : B → E) (m : ℕ) :
    (U.op ρ)^[m] (avg f) = avg (fun b => (U.op ρ)^[m] (f b)) := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply',ih,op_avg]

theorem pow_smul (t : ℝ) (v : E) (m : ℕ) :
    (U.op ρ)^[m] (t • v) = t • (U.op ρ)^[m] v := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply',ih,op_smul]

end Channel

end
end Multiplicity

