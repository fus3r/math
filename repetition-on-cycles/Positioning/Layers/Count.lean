import Positioning.Cayley.Mean
import Mathlib.Analysis.Real.Sqrt

/-!
Scalar estimates on finite supports of the type action in multiplicity.tex §5.
We use counting norms on points, probability norms on the step alphabet.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

def flag (P : Prop) : ℝ := if P then 1 else 0
@[simp] theorem flag_true {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] theorem flag_false {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

variable [Fintype X]

def mass (f : X → ℝ) : ℝ := ∑ x, f x ^ 2
def support (f : X → ℝ) : Finset X := univ.filter (fun x => f x ≠ 0)

@[simp] theorem mem_support {f : X → ℝ} {x : X} : x ∈ support f ↔ f x ≠ 0 := by
  simp [support]

theorem mass_pos (f : X → ℝ) : 0 ≤ mass f := sum_nonneg fun _ _ => sq_nonneg _

theorem l1_sq (f : X → ℝ) : (∑ x, f x)^2 ≤ (support f).card * mass f := by
  have he : ∑ x ∈ support f, f x = ∑ x, f x :=
    sum_subset (subset_univ _) (fun x _ hx => by simpa using hx)
  have he' : ∑ x ∈ support f, (f x)^2 = mass f :=
    sum_subset (subset_univ _) (fun x _ hx => by simp [show f x = 0 by simpa using hx])
  have hh := sum_mul_sq_le_sq_mul_sq (support f) (fun _ => 1) f
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,he,he'] using hh

variable [Fintype I]

def edge (s : I → Equiv.Perm X) (f : X → ℝ) (i : I) := ∑ x, f x * f (s i x)

def Sparse (s : I → Equiv.Perm X) (t : ℝ) (x : X) : Prop :=
  ∀ y : X, (𝔼 i, flag (s i x = y)) ≤ t

omit [Fintype I] in
theorem edge_sum (s : I → Equiv.Perm X) (f : X → ℝ) (i : I) :
    edge s f i = ∑ x, ∑ y, f x * f y * flag (s i x = y) := by
  simp [edge,flag,mul_ite]

theorem sparse_mean {s : I → Equiv.Perm X} {t : ℝ} (ht : 0 ≤ t)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≠ 0 → Sparse s t x) :
    (𝔼 i, edge s f i) ≤ t * (support f).card * mass f := by
  simp_rw [edge_sum,expect_sum_comm,← mul_expect]
  have hu (x y : X) : f x * f y * (𝔼 i, flag (s i x = y)) ≤ f x * f y * t := by
    by_cases hz : f x = 0
    · simp [hz]
    exact mul_le_mul_of_nonneg_left (h _ hz _) (mul_nonneg (hf _) (hf _))
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => hu x y).trans ?_
  simp only [← sum_mul,← mul_sum]
  have hh := mul_le_mul_of_nonneg_right (l1_sq f) ht
  rw [sq] at hh
  exact hh.trans_eq (by ring)

end
end Multiplicity.Layers

