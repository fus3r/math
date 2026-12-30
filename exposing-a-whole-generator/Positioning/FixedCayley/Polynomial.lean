import Positioning.FixedCayley.Support
import Positioning.FixedCayley.Starter

/-! Polynomial substitution on the old variables, and its action on
the explicit eigendiagonal of a finite block. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Polynomial Ring

variable {n : ℕ} {X Y : FieldOp n} {F G : TreeOp} {M ε z w : ℝ}

abbrev Coupled {n : ℕ} (X : FieldOp n) (F : TreeOp) := Approx True (Uses n) X F

theorem coupled_one (n : ℕ) : Coupled (1 : FieldOp n) 1 :=
  (Poly.one (uses_one _)).approx

theorem coupled_zero (n : ℕ) : Coupled (0 : FieldOp n) 0 :=
  Poly.zero.approx

theorem Coupled.prod (h : Coupled X F) (hy : Coupled Y G) : Coupled (X*Y) (F*G) :=
  h.mul hy fun _ _ hu hv => hu.mul hv

theorem Coupled.pow (h : Coupled X F) (j : ℕ) : Coupled (X^j) (F^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact coupled_one n
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.prod h

def polyField (X : FieldOp n) (q : Polynomial ℝ) : FieldOp n :=
  fun t i => aeval (X t i) q

theorem Coupled.polynomial (h : Coupled X F) (q : Polynomial ℝ) :
    Coupled (polyField X q) (aeval F q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : polyField X (p+q) = polyField X p + polyField X q := by
      funext t i
      rw [polyField,map_add]; rfl
    rw [he,map_add]
    exact hp.add hq
  | monomial j a =>
    have he : polyField X (monomial j a) = a • X^j := by
      funext t i
      rw [polyField,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,
        Pi.smul_apply,Pi.smul_apply,Pi.pow_apply,Pi.pow_apply]
    rw [he,aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact (h.pow j).smul a

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]

theorem diag_aeval (e : OrthonormalBasis I ℂ E) (f : I → ℝ) (q : Polynomial ℝ) :
    aeval (diag e f) q = diag e (fun i => q.eval (f i)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq,diag_add,eval_add]
  | monomial j a =>
    simp only [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,diag_pow,
      diag_smul,eval_monomial]

def invClip (z w x : ℝ) : ℝ := (max w (z-x))⁻¹

theorem continuous_invClip (z : ℝ) (hw : 0 < w) : Continuous (invClip z w) :=
  (continuous_const.max (continuous_const.sub continuous_id)).inv₀
    (fun _ => (hw.trans_le (le_max_left _ _)).ne')

theorem finite_approx [FiniteDimensional ℂ E] {A : Op E} (hA : IsSelfAdjoint A)
    (hw : 0 < w) (he : 0 ≤ ε) (hM : ‖A‖ ≤ M) {q : Polynomial ℝ}
    (hq : ∀ x ∈ Set.Icc (-M) M, |q.eval x - invClip z w x| < ε) :
    ‖inverse (clip hA z w) - aeval A q‖ ≤ ε := by
  have heq := diag_aeval (eigenBasis hA) (eigenVal hA) q
  rw [eigen_diag] at heq
  rw [clip_diag hA z hw,heq,diag_sub]
  apply diag_norm _ _ he
  intro i
  rw [abs_sub_comm]
  exact (hq _ (abs_le.mp ((eigen_abs hA _).trans hM))).le

end
end FixedCayley
