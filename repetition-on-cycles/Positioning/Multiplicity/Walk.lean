import Positioning.Multiplicity.Split

/-!
Paths with separate base and duplicate coordinates. The amplitude keeps
the original denominator when an edge is deleted or reweighted.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

structure Walk (G B J : Type*) where
  step : B → J → G
  amp : B → J → ℝ
  bound : ∀ b j, |amp b j| ≤ 1

abbrev Path (B : Type*) (k : ℕ) := Fin k → B

theorem avg_unique [Fintype B] [Unique B] (f : B → E) : avg f = f default := by
  simpa only [avg_const] using avg_congr
    (f := f) (g := fun _ => f default) (fun b => by rw [Unique.eq_default b])

theorem avg_cons (k : ℕ) [Fintype B] (f : Path B (k+1) → E) :
    avg f = avg (fun b => avg (fun u : Path B k => f (Fin.cons b u))) := by
  let e := Fin.consEquiv (n := k) (fun _ => B)
  rw [← avg_equiv e (fun x => f (e x)) f (by intros; rfl), avg_prod]
  rfl

theorem expect_cons (k : ℕ) [Fintype B] (f : Path B (k+1) → ℝ) :
    (𝔼 b, f b) = 𝔼 x, 𝔼 u : Path B k, f (Fin.cons x u) := by
  let e := Fin.consEquiv (n := k) (fun _ => B)
  rw [← Fintype.expect_equiv e (fun x => f (e x)) f (by intros; rfl), Cayley.mean_prod]
  rfl

namespace Walk
variable (W : Walk G B J)

def run : {k : ℕ} → Path B k → Path J k → G
  | 0, _, _ => 1
  | _+1, b, j => W.step (b 0) (j 0) * run (fun i => b i.succ) (fun i => j i.succ)

def weight {k : ℕ} (b : Path B k) (j : Path J k) : ℝ := ∏ i, W.amp (b i) (j i)

variable {k : ℕ}

@[simp] theorem run_cons (x : B) (y : J) (b : Path B k) (j : Path J k) :
    W.run (Fin.cons x b) (Fin.cons y j) = W.step x y * W.run b j := by simp [run]

omit [Group G] in
@[simp] theorem weight_cons (x : B) (y : J) (b : Path B k) (j : Path J k) :
    W.weight (Fin.cons x b) (Fin.cons y j) = W.amp x y * W.weight b j := by
  simp [weight, Fin.prod_univ_succ]

omit [Group G] in
theorem weight_bound (b : Path B k) (j : Path J k) : |W.weight b j| ≤ 1 := by
  rw [weight, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => W.bound _ _)

theorem run_core {K : Type*} [Group K] (π : G →* K)
    (h : ∀ b i j, π (W.step b i) = π (W.step b j))
    (b : Path B k) (i j : Path J k) : π (W.run b i) = π (W.run b j) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, run, map_mul, map_mul, h _ (i 0) (j 0), ih _ (fun t => i t.succ)
      (fun t => j t.succ)]

variable [Fintype B] [Fintype J] (ρ : Rep G E)

def op (v : E) := expansion ρ W.step W.amp v

theorem expand (k : ℕ) (z : E) :
    (W.op ρ)^[k] z = expansion ρ (W.run (k := k)) W.weight z := by
  induction k with
  | zero => simp [expansion, avg_unique, run, weight]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, op]
    unfold expansion
    rw [avg_cons]
    refine avg_congr fun x => ?_
    simp_rw [avg_cons k]
    rw [avg_comm (fun u : Path B k => fun y =>
      avg fun v : Path J k => W.weight (Fin.cons x u) (Fin.cons y v) •
        ρ (W.run (Fin.cons x u) (Fin.cons y v)) z)]
    refine avg_congr fun y => ?_
    simp only [run_cons, weight_cons, action, action_avg, map_smul, mul_smul, avg_smul]

/-- Every vector in the high spectral space has such uniformly bounded
preimages. This formulation also covers a single eigenvector. -/
def High (C : ℝ) (v : E) : Prop :=
  ‖v‖ ≤ 1 ∧ ∀ k : ℕ, ∃ z, ‖z‖ ≤ C^k ∧ v = (W.op ρ)^[k] z

theorem op_smul (t : ℝ) (v : E) : W.op ρ (t • v) = t • W.op ρ v := by
  unfold op expansion
  simp only [map_smul]
  simp_rw [smul_comm _ t]
  simp only [avg_smul]

theorem high_of_eigen {v : E} (hv : ‖v‖ ≤ 1) {a C : ℝ} (ha : a ≠ 0)
    (hC : |a|⁻¹ ≤ C) (he : W.op ρ v = a • v) : W.High ρ C v := by
  refine ⟨hv,fun k => ⟨(a⁻¹)^k • v, ?_, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
    exact (mul_le_of_le_one_right (by positivity) hv).trans
      (pow_le_pow_left₀ (by positivity) hC _)
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, op_smul, he, pow_succ, smul_smul,
        mul_assoc, inv_mul_cancel₀ ha, mul_one]
      exact ih

end Walk

end
end Multiplicity

