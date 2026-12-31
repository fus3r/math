import Positioning.Layers.Count

/-! Edges crossing levels have a small outgoing or incoming marginal.
The estimate is applied to their union, without summing a cost per level. -/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] [Fintype I] [Nonempty I]
    (σ : I → Equiv.Perm X) (f : X → ℝ) (P : X → X → Prop)

def flow := 𝔼 i, ∑ x, f x * f (σ i x) * flag (P x (σ i x))

omit [Fintype I] [Nonempty I] in
theorem flow_sq (g : Equiv.Perm X) :
    (∑ x, f x * f (g x) * flag (P x (g x)))^2 ≤
      (∑ x, f x ^ 2 * flag (P x (g x))) * mass f := by
  have he (x : X) : (f x * flag (P x (g x)))^2 = f x ^ 2 * flag (P x (g x)) := by
    unfold flag; split <;> simp
  have hs := sum_mul_sq_le_sq_mul_sq univ (fun x => f x * flag (P x (g x))) (fun x => f (g x))
  rw [Equiv.sum_comp g (fun x => f x ^ 2)] at hs
  simpa only [he,mul_right_comm (f _) (flag _),mass] using hs

theorem crossing {r : ℝ} (h : ∀ x, (𝔼 i, flag (P x (σ i x))) ≤ r) :
    flow σ f P ≤ Real.sqrt r * mass f := by
  have hc := (Cayley.mean_sq (fun i => ∑ x, f x * f (σ i x) * flag (P x (σ i x)))).trans
    (expect_le_expect (fun i _ => flow_sq f P (σ i)))
  rw [← expect_mul,expect_sum_comm _ _ (fun i x => f x ^ 2 * flag (P x (σ i x)))] at hc
  simp only [← mul_expect] at hc
  have hh : ∑ x, f x ^ 2 * (𝔼 i, flag (P x (σ i x))) ≤ mass f * r := by
    unfold mass; rw [sum_mul]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h _) (sq_nonneg _)
  have he := Real.le_sqrt_of_sq_le (hc.trans (mul_le_mul_of_nonneg_right hh (mass_pos f)))
  rw [mul_comm (mass f) r,mul_assoc,← sq,Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (mass_pos f)] at he
  exact he

omit [Nonempty I] in
theorem reverse_flow (rev : Equiv.Perm I) (h : ∀ i, σ (rev i) = (σ i)⁻¹) :
    flow σ f (fun x y => P y x) = flow σ f P := by
  apply Fintype.expect_equiv rev
  intro i
  apply Fintype.sum_equiv (σ i)
  intro x
  simp [h,mul_comm]

end
end Multiplicity.Layers

