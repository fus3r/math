import Positioning.FixedCayley.SecondOrder
import Positioning.FixedCayley.AuxScale

/-! The part supported on old generators has a favorable sign. The
first correction pays for the pairing through the unperturbed resolvent.
The extra drift pays for the variance and fourth-order scalar error. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

def oldTerm {M : Type} [Ring M] [Algebra ℝ M] (A R : M) (u v α d t g e : ℝ) :=
  ((v*α-v*u^2*(2*t)) • (A*R*R*A) - d • (1 : M)) +
    (u^2) • ((2*g) • (1 : M) + v^2 • ((2*e) • (A*R*R*A)))

theorem center_approx {n : ℕ} {A R C : FieldOp n} {B S F : TreeOp}
    (ha : PairedOdd A B) (hr : PairedEven R S) (hc : PairedEven C F) (u v α d : ℝ) :
    Centered (approxTerm (prior A) (prior R) (prior C) (nextLetter n) u v α d)
      (oldTerm A R u v α d (mean S) (mean F) (mean (S*B*F*B*S))) := by
  have hh := ((centered_first ha.coupled hr.coupled u v).add
    (centered_second ha.coupled hr.coupled u v α d)).add (centered_variance ha hr hc u v)
  rw [zero_add] at hh
  exact hh

variable {u v t g e N L w : ℝ}

theorem AuxScale.scalar_cost (h : AuxScale N L v w) (hu : |u| ≤ N) (hg : g ≤ 1) :
    2*u^2*g + 8*u^2*v^2*(√w)⁻¹*L^2 ≤ increment u + w*N^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hs
  have he := beta_lower (by norm_num : (0:ℝ) ≤ 1) le_rfl u
  rw [beta_one] at he
  have hv := mul_le_mul_of_nonneg_left h.variance (sq_nonneg u)
  linarith only [he,hv,mul_le_mul_of_nonneg_left hs (sq_nonneg u),
    mul_le_mul_of_nonneg_left hs h.wpos.le,mul_le_mul_of_nonneg_left hg (sq_nonneg u)]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {A R : Op E}

theorem double_sandwich (hA : IsSelfAdjoint A) (hR : IsSelfAdjoint R) (x : E) :
    form (A*R*R*A) x = ‖R (A x)‖^2 := by
  rw [mul_assoc A R R,form_sandwich hA,form_pair,mul_apply_eq_comp,pair_sa hR,pair_self]

theorem AuxScale.old_cost (h : AuxScale N L v w) (hu : |u| ≤ N) (ht : 0 ≤ t)
    (hg : g ≤ 1) (he : e ≤ (√w)⁻¹) (hA : IsSelfAdjoint A) (hR : IsSelfAdjoint R)
    (ha : ‖A‖ ≤ 2) (hr : ‖R‖ ≤ L) :
    Upper (oldTerm A R u v (beta u t) (increment u+w*N^2) t g e) 0 := by
  intro x
  have h₀ : 0 ≤ form (A*R*R*A) x := by rw [double_sandwich hA hR]; positivity
  have h₁ : form (A*R*R*A) x ≤ 4*L^2*‖x‖^2 := by
    have hh := upper_of_norm (norm_prod (norm_prod (norm_prod ha hr) hr) ha) x
    linarith
  have h₂ : e*form (A*R*R*A) x ≤ (√w)⁻¹*(4*L^2*‖x‖^2) :=
    mul_le_mul he h₁ h₀ (by positivity)
  have hc : v*beta u t - v*u^2*(2*t) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left (beta_le ht u) h.vpos.le]
  simp only [oldTerm,form_add,form_sub,form_smul,form_one,zero_mul]
  linarith only [mul_nonpos_of_nonpos_of_nonneg hc h₀,
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ u^2*v^2),
    mul_le_mul_of_nonneg_right (h.scalar_cost hu hg) (sq_nonneg ‖x‖)]

end
end FixedCayley
