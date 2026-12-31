import Positioning.Quasirandom.Orbit

/-! A coefficient bound for the core, proved by counting orthogonal
eigenvectors of the orbit Gram operator. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {N : Type} [Fintype N] [DecidableEq N] {p : ℕ} [Fact p.Prime]

variable (π : Unitary (SL N (ZMod p)) E) (y : E)

theorem eigenvalue (hn : 3 ≤ Fintype.card N)
    (hy : ∀ x, (∀ g, π g x = x) → ⟪y,x⟫_ℂ = 0)
    {a : ℝ} {x : E} (hx : ‖x‖ = 1) (he : gram π y x = (a:ℂ) • x) :
    (↑(p-1) : ℝ) * a ≤ Fintype.card (SL N (ZMod p)) * ‖y‖^2 := by
  by_cases h : ∀ g, π g x = x
  · have hh (g) : ⟪π g y,x⟫_ℂ = 0 := by
      exact ((congrArg (⟪π g y,·⟫_ℂ) (h g).symm).trans
        ((π g).inner_map_map _ _)).trans (hy x h)
    rw [← gram_unit π y hx he]
    simp only [hh,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sum_const_zero,mul_zero]
    positivity
  obtain ⟨z,hz,hz'⟩ := dimension hn π (gram_action π y) h he
  calc
    _ = ∑ t : (ZMod p)ˣ, ∑ g, ‖⟪π g y,z t⟫_ℂ‖^2 := by
        have hu (t) := gram_unit π y (hz.1 t) (hz' t)
        simp only [hu,sum_const,card_univ,ZMod.card_units,nsmul_eq_mul]
    _ ≤ ∑ _g : SL N (ZMod p), ‖y‖^2 := by
        rw [sum_comm]
        apply sum_le_sum
        intro g _
        simp_rw [norm_inner_symm (π g y)]
        exact (hz.sum_inner_products_le (π g y)).trans_eq (by rw [(π g).norm_map])
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

theorem moment [FiniteDimensional ℂ E] (hn : 3 ≤ Fintype.card N)
    (hy : ∀ x, (∀ g, π g x = x) → ⟪y,x⟫_ℂ = 0) (x : E) :
    (↑(p-1) : ℝ) * (∑ g, ‖⟪π g y,x⟫_ℂ‖^2) ≤
      Fintype.card (SL N (ZMod p)) * ‖y‖^2 * ‖x‖^2 := by
  let e := (gram_symm π y).eigenvectorBasis rfl
  let a := (gram_symm π y).eigenvalues rfl
  have he (i) : gram π y (e i) = (a i:ℂ) • e i :=
    (gram_symm π y).apply_eigenvectorBasis rfl i
  have hu : (∑ g, ‖⟪π g y,x⟫_ℂ‖^2) = ∑ i, a i * ‖⟪e i,x⟫_ℂ‖^2 := by
    apply Complex.ofReal_injective
    rw [← gram_sum,← e.sum_inner_mul_inner,Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← gram_symm π y (e i) x,he,inner_smul_left,Complex.conj_ofReal,
      mul_comm,mul_assoc,inner_product,Complex.ofReal_mul]
  rw [hu,← e.sum_sq_norm_inner_right x,mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (eigenvalue π y hn hy (e.norm_eq_one i) (he i)) (sq_nonneg _)

end
end Multiplicity.Quasirandom

