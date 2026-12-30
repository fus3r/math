import Positioning.FixedCayley.Gram
import Positioning.FixedCayley.FreshDirection
import Mathlib.Algebra.QuadraticDiscriminant

/-! The squared weighted first moment is controlled by one unweighted
ratio. All estimates apply to arbitrary subsets of the fresh sample. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {E G : Type} [Group G] [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : G → Op E} {k : G → ℂ}

def hsPair (A B : Op E) := (tr (star A * B)).re

theorem hsPair_swap (A B : Op E) : hsPair A B = hsPair B A := by
  have he := tr_star (star A * B)
  rw [star_mul,star_star,Complex.star_def] at he
  rw [hsPair,hsPair,he,Complex.conj_re]

theorem hsPair_cauchy (A B : Op E) : hsPair A B ^ 2 ≤ hs2 A * hs2 B := by
  have hh : ∀ x : ℝ, 0 ≤ hs2 A * (x*x) + (2*hsPair A B)*x + hs2 B := by
    intro x
    have he := hs2_nonneg (x • A + B)
    have hc := hsPair_swap B A
    simp only [hs2,hsPair,star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,
      mul_smul_comm,tr_add,tr_rsmul,Complex.add_re,Complex.re_ofReal_mul] at he hc ⊢
    rw [hc] at he
    linarith
  have h := discrim_le_zero hh
  unfold discrim at h
  linarith

theorem hsPair_sum {I : Type} [Fintype I] (A : Op E) (f : I → Op E) (a : I → ℝ) :
    hsPair A (∑ i, a i • f i) = ∑ i, a i * hsPair A (f i) := by
  simp only [hsPair,mul_sum,mul_smul_comm,tr_sum,Complex.re_sum,tr_rsmul,Complex.re_ofReal_mul]

namespace GramLaw
variable (h : GramLaw Y k)
include h

theorem corr (g g' : G) : hsPair (Y g) (Y g') = (k (g⁻¹*g')).re := by
  rw [hsPair,h.pair]

theorem uniform (g : G) : |(k g).re| ≤ (k 1).re := by
  have he := hsPair_cauchy (Y 1) (Y g)
  rw [h.corr,inv_one,one_mul,h.norm,h.norm] at he
  rwa [← sq_le_sq₀ (abs_nonneg _) h.nonneg,sq_abs,pow_two ((k 1).re)]

theorem corr_sum (P : G → Prop) (f : G → G) :
    (∑ x, ind (P x) * (k (f x)).re)^2 ≤
      (k 1).re * ∑ x, ∑ y, |(k ((f x)⁻¹ * f y)).re| := by
  let B := ∑ x, ind (P x) • Y (f x)
  have he := hsPair_cauchy (Y 1) B
  rw [h.norm] at he
  have hh : hsPair (Y 1) B = ∑ x, ind (P x) * (k (f x)).re := by
    simp only [B,hsPair_sum,h.corr,inv_one,one_mul]
  rw [hh] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  change hsPair B B ≤ _
  rw [hsPair_sum B (fun x => Y (f x)) (fun x => ind (P x))]
  refine sum_le_sum fun x _ => ?_
  rw [hsPair_swap,hsPair_sum _ (fun x => Y (f x)) (fun x => ind (P x)),mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [h.corr]
  by_cases hx : P x <;> by_cases hy : P y <;> simp [ind,hx,hy,le_abs_self]

theorem corr_avg (P : G → Prop) (f : G → G) :
    avg (fun x => ind (P x) * (k (f x)).re)^2 ≤
      (k 1).re * avg (fun t => |(k (ratioMap f t)).re|) := by
  rw [avg,avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,div_pow,← mul_div_assoc,
    sq (Fintype.card G:ℝ)]
  exact div_le_div_of_nonneg_right (h.corr_sum P f) (by positivity)
end GramLaw

end
end FixedCayley
