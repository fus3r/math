import Positioning.Quasirandom.Square

/-! Masked expansion. The error for a squared coefficient is
at most ε times the product of the two second moments. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

variable {s : I → G} {ε r : ℝ}

omit [Nonempty I] in
theorem mixed_square (hm : Mixing s ε) (f : G → ℝ) :
    (𝔼 a, square (scalar s (centered (twin f a)))) ≤ ε^2 * (square f)^2 := by
  rw [← twin_square f,mul_expect]
  apply expect_le_expect
  intro a _
  refine (hm _ (centered_mean _)).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  change square _ ≤ _
  rw [centered_square]
  exact sub_le_self _ (sq_nonneg _)

theorem second (hm : Mixing s ε) (he : 0 ≤ ε) (f h : G → ℝ) :
    (𝔼 i, coefficient f h (s i)^2) ≤ (𝔼 b, coefficient f h b ^ 2) +
      ε * (square f * square h) := by
  rw [twin_average,show (𝔼 b, coefficient f h b ^ 2) = _ from twin_average id f h,
    ← sub_le_iff_le_add']
  simp_rw [← expect_sub_distrib,← sub_mul,← centered_shift]
  let F : G × G → ℝ := fun x => scalar s (centered (twin f x.1)) x.2
  let H : G × G → ℝ := fun x => twin h x.1 x.2
  have hc := expect_mul_sq_le_sq_mul_sq univ F H
  rw [Cayley.mean_prod,Cayley.mean_prod (fun x => F x ^ 2),
    Cayley.mean_prod (fun x => H x ^ 2)] at hc
  change _ ≤ (𝔼 a, square (scalar s (centered (twin f a)))) * (𝔼 a, square (twin h a)) at hc
  rw [twin_square] at hc
  apply le_of_sq_le_sq _ (mul_nonneg he (mul_nonneg (square_nonneg _) (square_nonneg _)))
  exact hc.trans ((mul_le_mul_of_nonneg_right (mixed_square hm f) (sq_nonneg _)).trans_eq
    (by ring))

theorem masked (hr : Small G r) (hm : Mixing s ε) (he : 0 ≤ ε)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) (f h : G → ℝ) (hf : (𝔼 g, f g) = 0) :
    (𝔼 i, w i * coefficient f h (s i))^2 ≤
      (ε+r) * (square f * square h) := by
  have hu : (𝔼 i, w i^2) ≤ 1 := expect_bound fun i => by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
  refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  refine (mul_le_of_le_one_left (expect_nonneg fun _ _ => sq_nonneg _) hu).trans ?_
  refine (second hm he f h).trans ?_
  rw [add_mul,add_comm]
  exact add_le_add_right (hr _ hf h) _

theorem centered_mask (hr : Small G r) (hm : Mixing s ε) (he : 0 ≤ ε)
    (w : I → ℝ) (hw : ∀ i, |w i| ≤ 1) (f : G → ℝ) :
    |𝔼 i, w i * (coefficient f f (s i) - (𝔼 g, f g)^2)| ≤
      Real.sqrt (ε+r) * square f := by
  have h := masked hr hm he w hw (centered f) (centered f) (centered_mean f)
  simp_rw [centered_coeff,← sq] at h
  have hs : square (centered f) ≤ square f := by
    rw [centered_square]; exact sub_le_self _ (sq_nonneg _)
  have hc := square_nonneg (centered f)
  apply le_trans _ (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (ε+r)))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hc)
  rw [sq_abs,mul_pow,Real.sq_sqrt']
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

end
end Multiplicity.Quasirandom

