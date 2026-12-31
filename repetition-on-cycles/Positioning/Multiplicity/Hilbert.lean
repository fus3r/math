import Positioning.Cayley.Mean
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Group

/-!
Finite averages in a real Hilbert space, with no bound on dimension.
Complex unitary representations can be viewed here with their real inner product.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

abbrev Rep (G E : Type*) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  G →* (E ≃ₗᵢ[ℝ] E)

section Averages
variable [Fintype B] [Fintype J]

def avg (f : B → E) : E := (Fintype.card B : ℝ)⁻¹ • ∑ b, f b

theorem avg_congr {f g : B → E} (h : ∀ b, f b = g b) : avg f = avg g :=
  congrArg avg (funext h)

theorem avg_add (f g : B → E) : avg (fun b => f b + g b) = avg f + avg g := by
  simp [avg, sum_add_distrib, smul_add]

theorem avg_sub (f g : B → E) : avg (fun b => f b - g b) = avg f - avg g := by
  simp [avg, sum_sub_distrib, smul_sub]

theorem avg_smul (t : ℝ) (f : B → E) : avg (fun b => t • f b) = t • avg f := by
  simp only [avg, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem avg_const [Nonempty B] (x : E) : avg (fun _ : B => x) = x := by
  have hn : (Fintype.card B : ℝ) ≠ 0 := by positivity
  rw [avg, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn]

theorem avg_inner (f : B → E) (x : E) : ⟪avg f, x⟫ = 𝔼 b, ⟪f b, x⟫ := by
  rw [avg, real_inner_smul_left, sum_inner, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem inner_avg (f : B → E) (x : E) : ⟪x, avg f⟫ = 𝔼 b, ⟪x, f b⟫ := by
  rw [avg, real_inner_smul_right, inner_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

theorem norm_avg (f : B → E) : ‖avg f‖ ≤ 𝔼 b, ‖f b‖ := by
  rw [avg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

theorem avg_sq (f : B → E) : ‖avg f‖^2 = 𝔼 b, 𝔼 b', ⟪f b, f b'⟫ := by
  rw [← real_inner_self_eq_norm_sq, avg_inner]
  simp only [inner_avg]

theorem avg_comm (f : B → J → E) : avg (fun b => avg (f b)) = avg (fun j => avg (fun b => f b j)) := by
  simp only [avg, ← smul_sum]
  rw [sum_comm, smul_comm]

theorem avg_prod (f : B × J → E) :
    avg f = avg (fun b => avg (fun j => f (b,j))) := by
  rw [avg, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, mul_inv, mul_smul]
  simp only [avg, ← smul_sum]

theorem avg_equiv (e : B ≃ J) (f : B → E) (g : J → E) (h : ∀ b, f b = g (e b)) :
    avg f = avg g := by
  rw [avg, avg, Fintype.card_congr e, Fintype.sum_equiv e f g h]

theorem real_lift (f : B → ℝ) (v : E) : avg (fun b => f b • v) = (𝔼 b, f b) • v := by
  rw [avg, ← sum_smul, Fintype.expect_eq_sum_div_card, div_eq_inv_mul, mul_smul]

theorem expect_bound [Nonempty B] {f : B → ℝ} {a : ℝ} (h : ∀ b, f b ≤ a) : (𝔼 b, f b) ≤ a :=
  (expect_le_expect (fun b _ => h b)).trans_eq (Fintype.expect_const _)

theorem expect_abs [Nonempty B] {f : B → ℝ} {a : ℝ} (h : ∀ b, |f b| ≤ a) :
    |𝔼 b, f b| ≤ a := (abs_expect_le _ _).trans (expect_bound h)

theorem cs_avg [Nonempty B] {f : B → E} {t : B → ℝ} (x : E) (ht : ∀ b, |t b| ≤ 1) :
    (𝔼 b, t b * ⟪x, f b⟫)^2 ≤ ‖x‖^2 * 𝔼 b, ‖f b‖^2 := by
  refine (Cayley.mean_sq _).trans ?_
  rw [mul_expect]
  refine expect_le_expect fun b _ => ?_
  have he : |t b * ⟪x, f b⟫| ≤ ‖x‖ * ‖f b‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht b)).trans (abs_real_inner_le_norm _ _)
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2

end Averages

variable (ρ : Rep G E)

theorem action (a b : G) (v : E) : ρ (a*b) v = ρ a (ρ b v) := by rw [map_mul]; rfl

@[simp] theorem identity (v : E) : ρ 1 v = v := by rw [map_one]; rfl

theorem action_avg [Fintype B] (g : G) (f : B → E) :
    ρ g (avg f) = avg (fun b => ρ g (f b)) := by
  simp only [avg, map_smul, map_sum]

theorem action_inner (a b : G) (u v : E) :
    ⟪ρ a u, ρ b v⟫ = ⟪u, ρ (a⁻¹*b) v⟫ := by
  rw [← (ρ a).inner_map_map u, ← action, mul_inv_cancel_left]

theorem shift (a : G) (u v : E) : ⟪ρ a u, v⟫ = ⟪u, ρ a⁻¹ v⟫ := by
  simpa only [identity, mul_one] using action_inner ρ a 1 u v

theorem action_bound (g : G) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |⟪u, ρ g v⟫| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans hv

end
end Multiplicity

