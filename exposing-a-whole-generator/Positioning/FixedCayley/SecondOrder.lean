import Positioning.FixedCayley.Centering
import Positioning.FixedCayley.Parity
import Mathlib.Tactic.Module

/-! First and second order terms for the perturbed walk. At quadratic
order each occurrence of the incoming letter can be paired with the
other one through an old word. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD


section Ring
variable {M : Type} [Ring M] [Algebra ℝ M]

def firstTerm (A R V : M) (u v : ℝ) := u • (V - v • (A*R*V*R*A))

def secondTerm (A R V : M) (u v α d : ℝ) :=
  (v*α) • (A*R*R*A) - (v*u^2) • (A*R*V*R*V*R*A) - d • (1 : M)

def approxTerm (A R C V : M) (u v α d : ℝ) :=
  firstTerm A R V u v + secondTerm A R V u v α d +
    firstTerm A R V u v * C * firstTerm A R V u v

theorem square_expand (A R C V : M) (u v : ℝ) :
    firstTerm A R V u v * C * firstTerm A R V u v =
      (u^2) • (V*C*V - v • (V*(C*A*R)*V*R*A) -
        v • (A*R*(V*(R*A*C)*V)) + v^2 • (A*R*(V*(R*A*C*A*R)*V)*R*A)) := by
  simp only [firstTerm,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,smul_sub,mul_assoc]
  module

end Ring

variable {n : ℕ} {A R C : FieldOp n} {B S F : TreeOp}

theorem centered_first (ha : Coupled A B) (hr : Coupled R S) (u v : ℝ) :
    Centered (firstTerm (prior A) (prior R) (nextLetter n) u v) 0 := by
  have hh := ((((centered_letter n).left (ha.prod hr)).right hr).right ha).smul v
  have he := ((centered_letter n).sub hh).smul u
  simpa only [firstTerm,prior_mul,mul_zero,zero_mul,smul_zero,sub_zero] using he

theorem centered_second (ha : Coupled A B) (hr : Coupled R S) (u v α d : ℝ) :
    Centered (secondTerm (prior A) (prior R) (nextLetter n) u v α d)
      ((v*α-v*u^2*(2*mean S)) • (A*R*R*A) - d • (1 : FieldOp n)) := by
  have hh := ((((center_pair hr).left (ha.prod hr)).right hr).right ha).smul (v*u^2)
  have he := (((Centered.old (A*R*R*A)).smul (v*α)).sub hh).sub
    ((Centered.old (1 : FieldOp n)).smul d)
  simpa only [secondTerm,prior_mul,prior_one,mul_smul_comm,smul_mul_assoc,mul_one,
    smul_smul,sub_smul,mul_assoc] using he

theorem centered_variance (ha : PairedOdd A B) (hr : PairedEven R S) (hc : PairedEven C F)
    (u v : ℝ) :
    Centered (firstTerm (prior A) (prior R) (nextLetter n) u v * prior C *
      firstTerm (prior A) (prior R) (nextLetter n) u v)
      ((u^2) • ((2*mean F) • (1 : FieldOp n) +
        v^2 • ((2*mean (S*B*F*B*S)) • (A*R*R*A)))) := by
  have he₁ := (hc.odd ha).even hr
  have he₂ := (hr.odd ha).even hc
  have he₃ := (he₂.odd ha).even hr
  have hx := (((center_pair he₁.coupled).right hr.coupled).right ha.coupled).smul v
  have hy := ((center_pair he₂.coupled).left (ha.coupled.prod hr.coupled)).smul v
  have hz := ((((center_pair he₃.coupled).left (ha.coupled.prod hr.coupled)).right
    hr.coupled).right ha.coupled).smul (v^2)
  have he := ((((center_pair hc.coupled).sub hx).sub hy).add hz).smul (u^2)
  rw [square_expand]
  simp only [he₁.vanish,he₂.vanish,mul_zero,zero_smul,smul_zero,zero_mul,sub_zero] at he
  simpa only [prior_mul,mul_smul_comm,smul_mul_assoc,mul_one] using he

end
end FixedCayley
