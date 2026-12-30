import Positioning.FixedCayley.Walk

/-! The ratio along one edge and the exact scalar cost of introducing a
pair of inverse letters at a given root Green function. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

def ratio (x : ℝ) : ℝ := 2*x/(√(1+4*x^2)+1)
def beta (a g : ℝ) : ℝ := 2*a*ratio (g*a)

theorem ratio_abs (x : ℝ) : |ratio x| ≤ |x| := by
  have hs : 1 ≤ √(1+4*x^2) := one_le_sqrt.mpr (by simp [sq_nonneg])
  rw [ratio,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < √(1+4*x^2)+1),div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg x]

theorem ratio_lt_one (x : ℝ) : |ratio x| < 1 := by
  have hs : 2*|x| < √(1+4*x^2) := by
    rw [lt_sqrt (by positivity)]
    nlinarith [sq_abs x]
  rw [ratio,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < √(1+4*x^2)+1),div_lt_iff₀ (by positivity)]
  linarith

theorem ratio_sq (x : ℝ) : (ratio x)^2 < 1 := by
  simpa only [one_pow,sq_abs] using pow_lt_pow_left₀ (ratio_lt_one x) (abs_nonneg _) (by decide : 2 ≠ 0)

theorem ratio_eq (x : ℝ) : x*(1-ratio x^2) = ratio x := by
  have hs := sq_sqrt (by positivity : 0 ≤ 1+4*x^2)
  have hp : 0 < √(1+4*x^2)+1 := by positivity
  unfold ratio
  set s := √(1+4*x^2)
  field_simp
  nlinarith [congrArg (fun y : ℝ => y*x) hs]

theorem beta_eq (a g : ℝ) : beta a g = 2*a^2*g*(1-ratio (g*a)^2) := by
  unfold beta
  conv_lhs => rw [← ratio_eq (g*a)]
  ring

theorem beta_increment (a g : ℝ) : g*beta a g = increment (g*a) := by
  have hs := sq_sqrt (by positivity : 0 ≤ 1+4*(g*a)^2)
  have hp : 0 < √(1+4*(g*a)^2)+1 := by positivity
  unfold beta ratio increment
  set s := √(1+4*(g*a)^2)
  field_simp
  nlinarith

@[simp] theorem beta_one (a : ℝ) : beta a 1 = increment a := by
  simpa only [one_mul] using beta_increment a 1

@[simp] theorem beta_zero (g : ℝ) : beta 0 g = 0 := by simp [beta]

variable {a b g : ℝ}

theorem beta_nonneg (hg : 0 ≤ g) (a : ℝ) : 0 ≤ beta a g := by
  rw [beta_eq]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (ratio_sq _).le)

theorem beta_le (hg : 0 ≤ g) (a : ℝ) : beta a g ≤ 2*a^2*g := by
  rw [beta_eq]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))

theorem beta_lower (hg : 0 ≤ g) (hg' : g ≤ 1) (a : ℝ) :
    2*a^2*g-2*a^4 ≤ beta a g := by
  have h : |ratio (g*a)| ≤ |a| := by
    refine (ratio_abs _).trans ?_
    rw [abs_mul,abs_of_nonneg hg]
    exact mul_le_of_le_one_left (abs_nonneg _) hg'
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,sq_abs] at hs
  rw [beta_eq]
  nlinarith [mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (sq_nonneg _) hg').trans hs) (sq_nonneg a)]

theorem beta_square (a g : ℝ) : beta a g * (2+g*beta a g) = 4*g*a^2 := by
  rw [beta_increment,beta,ratio,increment]
  have hs : 0 < √(1+4*(g*a)^2)+1 := by positivity
  rw [show 2 + (√(1+4*(g*a)^2)-1) = √(1+4*(g*a)^2)+1 by ring]
  field_simp
  ring

theorem beta_le_increment (hg : 0 ≤ g) (hg' : g ≤ 1) (a : ℝ) :
    beta a g ≤ increment a := by
  have hb := beta_nonneg hg a
  have hi := increment_nonneg a
  have hh := beta_square a 1
  rw [beta_one] at hh
  by_contra! h
  have h₂ := mul_le_mul_of_nonneg_left
    (sq_le_sq₀ hi hb |>.mpr h.le) hg
  nlinarith [beta_square a g,congrArg (fun x : ℝ => x*g) hh]

theorem beta_lipschitz (hg : 0 ≤ g) (hg' : g ≤ 1)
    (ha : |a| ≤ 1/8) (hb : |b| ≤ 1/8) : |beta a g - beta b g| ≤ |a-b| := by
  have hd : 2 ≤ 2+g*(beta a g+beta b g) :=
    le_add_of_nonneg_right (mul_nonneg hg (add_nonneg (beta_nonneg hg _) (beta_nonneg hg _)))
  have he : (beta a g-beta b g)*(2+g*(beta a g+beta b g)) = (a-b)*(4*g*(a+b)) := by
    nlinarith [beta_square a g,beta_square b g]
  have hs : |a+b| ≤ 1/4 := (abs_add_le a b).trans (by linarith)
  have hc : |4*g*(a+b)| ≤ 2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*g)]
    nlinarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2 by norm_num)
  refine (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (by linarith : 0 ≤ 2+g*(beta a g+beta b g)),← abs_mul,he,abs_mul]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)

end
end FixedCayley
