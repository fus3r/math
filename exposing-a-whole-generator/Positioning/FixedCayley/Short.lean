import Positioning.FixedCayley.Degree

/-! The short-word trace test and the even moment bound for eigenvalue
counts, with the dimension normalization made explicit. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real Module

variable {n d k : ℕ} {a b : ℝ} {X : FieldOp n} {F : TreeOp} {t : Draw n}

def shortLength (k : ℕ) (p : Prime) := log (size p) / (k:ℝ)^3

def ShortAt (k : ℕ) (t : Draw n) : Prop :=
  ∀ (w : Word), Uses n w → w ≠ 1 → (w.toWord.length:ℝ) ≤ shortLength k t.1 →
    ∀ i, |(tr (wordOp n w t i)).re / (block t.1 i).dim| ≤ decay t.1 (1/8)

def Short : Prop := ∀ᶠ k : ℕ in atTop, ∀ n, n ≤ 2*k → ∀ᶠ t in draws n, ShortAt k t

theorem ShortAt.atom (h : ShortAt k t) {w : Word} (hu : Uses n w)
    (hd : (w.toWord.length:ℝ) ≤ shortLength k t.1) (i : Index t.1) :
    |(tr (wordOp n w t i)).re / (block t.1 i).dim - mean (shift w)| ≤ decay t.1 (1/8) := by
  by_cases hw : w = 1
  · have hh : ((block t.1 i).dim:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Block.dim_pos _).ne'
    rw [hw,map_one,Pi.one_apply,Pi.one_apply,tr_one,Complex.natCast_re,map_one,mean_one]
    change |((block t.1 i).dim:ℝ) / _ - 1| ≤ _
    rw [div_self hh,sub_self,abs_zero]
    exact (decay_pos _ _).le
  rw [mean_shift,ite_eq_right hw,sub_zero]
  exact h w hu hw hd i

theorem Expansion.trace (h : Expansion d a X F) (ht : ShortAt k t)
    (hd : (d:ℝ) ≤ shortLength k t.1) (i : Index t.1) :
    |(tr (X t i)).re / (block t.1 i).dim - mean F| ≤ a * decay t.1 (1/8) := by
  induction h with
  | zero => simp
  | atom w d hu hw => rw [one_mul]; exact ht.atom hu ((Nat.cast_le.mpr hw).trans hd) i
  | add _ _ h₁ h₂ =>
    rw [Pi.add_apply,Pi.add_apply,tr_add,Complex.add_re,add_div,mean_add,
      add_sub_add_comm,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h₁ hd) (h₂ hd))
  | smul x _ ih =>
    rw [Pi.smul_apply,Pi.smul_apply,tr_rsmul,Complex.re_ofReal_mul,mean_smul,mul_div_assoc,
      ← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hd) (abs_nonneg _)
  | mono _ he hb ih =>
    exact (ih ((Nat.cast_le.mpr he).trans hd)).trans
      (mul_le_mul_of_nonneg_right hb (decay_pos _ _).le)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem count_moment {A : Op E} (hA : IsSelfAdjoint A) (hb : 0 ≤ b) (j : ℕ) :
    (countAbove A b:ℝ) * b^(2*j) ≤ (tr (A^(2*j))).re := by
  have he := diag_pow (eigenBasis hA) (eigenVal hA) (2*j)
  rw [eigen_diag] at he
  rw [he,tr_diag,Complex.ofReal_re,countAbove_eigen hA]
  let S := univ.filter (fun i => b < eigenVal hA i)
  calc
    _ = ∑ _ ∈ S, b^(2*j) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, eigenVal hA i ^ (2*j) := sum_le_sum fun i hi =>
      pow_le_pow_left₀ hb (mem_filter.mp hi).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => by
      rw [pow_mul]; positivity

theorem tree_pow_le (F : TreeOp) (j : ℕ) : mean (F^j) ≤ ‖F‖^j := by
  apply (le_abs_self _).trans
  refine (mean_bound _).trans ?_
  induction j with
  | zero =>
    rw [pow_zero,pow_zero]
    simpa only [map_one] using shift_norm 1
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

end
end FixedCayley
