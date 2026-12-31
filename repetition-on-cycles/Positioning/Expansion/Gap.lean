import Positioning.Expansion.Regular

/-! A half-lazy walk has a uniform scalar contraction as soon as its
unaveraged displacement ratio is bounded. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

def slow (s : I → G) (j : I × Bool) : G := if j.2 then s j.1 else 1

omit [Fintype G] [Nonempty I] in
theorem slow_apply (s : I → G) (f : G → ℝ) (g : G) :
    scalar (slow s) f g = 𝔼 i, (f (g * s i) + f g) / 2 := by
  rw [scalar,Cayley.mean_prod]
  apply expect_congr rfl
  intro i _
  rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp [slow]

theorem midpoint (f : G → ℝ) (s : G) :
    (𝔼 g, ((f (g*s) + f g) / 2)^2) = (𝔼 g, f g ^ 2) - dirichlet f s / 4 := by
  have he (a b : ℝ) : ((a+b)/2)^2 = (a^2 + b^2) / 2 - (a-b)^2 / 4 := by ring
  have ht : (𝔼 g, f (g*s)^2) = 𝔼 g, f g^2 := Cayley.mean_perm (Equiv.mulRight s) (fun g => f g ^ 2)
  simp only [he,expect_sub_distrib,← expect_div,expect_add_distrib,ht,dirichlet]
  ring

theorem slow_sq (s : I → G) (f : G → ℝ) :
    (𝔼 g, (scalar (slow s) f g)^2) ≤ (𝔼 g, f g ^ 2) - (𝔼 i, dirichlet f (s i)) / 4 := by
  simp only [slow_apply]
  refine (expect_le_expect (fun g _ => Cayley.mean_sq (fun i => (f (g*s i) + f g) / 2))).trans ?_
  rw [expect_comm]
  simp only [midpoint,expect_sub_distrib,Fintype.expect_const,← expect_div,le_refl]

def ratio (u : ℝ) := Real.sqrt (1 - 1/(2*u))

theorem ratio_lt {u : ℝ} (hu : 1 ≤ u) : ratio u < 1 := by
  have ht : 0 < 1 / (2*u) := by
    have : 0 < u := by linarith
    positivity
  exact (Real.sqrt_lt' one_pos).mpr (by linarith)

theorem contract {u : ℝ} (hu : 1 ≤ u) {a b : ℝ} (h : 2*a ≤ u*b) :
    a - b/4 ≤ (ratio u)^2 * a := by
  have hu' : 0 < u := by linarith
  have ht : 1 / (2*u) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [ratio,Real.sq_sqrt (sub_nonneg.mpr ht),sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact sub_le_sub_left ((div_le_iff₀ (by positivity)).mpr (by linarith)) _

theorem Uniform.slow {C : ℝ} {s : I → G} (h : Uniform s C)
    (hu : 1 ≤ C^2 * Fintype.card I) : Mixing (slow s) (ratio (C^2 * Fintype.card I)) :=
  fun f hf => (slow_sq s f).trans (contract hu (poincare h f hf))

end
end Multiplicity.Expansion

