import Positioning.Cutoff.Iteration

/-! The absolute value of a self-adjoint contraction using the
iteration applied to one minus its square. -/
namespace Multiplicity.Cutoff
open Filter Topology
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A B S : E →L[ℝ] E} {c : ℝ}

theorem run_symm (h : SymmetricOp A) (n : ℕ) : SymmetricOp ⇑(run A n : E →L[ℝ] E) := by
  induction n with
  | zero => intro x y; simp [run]
  | succ n ih =>
    intro x y
    simp only [run,smul_apply,add_apply,
      mul_apply_eq_comp,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right,h _ _,ih _ _]

theorem run_comm (h : Commute S A) (n : ℕ) : Commute S (run A n) := by
  induction n with
  | zero => exact Commute.zero_right _
  | succ n ih => exact (h.add_right (ih.mul_right ih)).smul_right _

theorem limit_comm (h : Commute S A) (hb : Tendsto (run A) atTop (𝓝 B)) : Commute S B :=
  tendsto_nhds_unique_of_eventuallyEq (hb.const_mul S) (hb.mul_const S)
    (.of_forall fun n => (run_comm h n).eq)

theorem limit_symm (h : SymmetricOp A) (hb : Tendsto (run A) atTop (𝓝 B)) : SymmetricOp B := by
  have he (x : E) : Tendsto (fun n => run A n x) atTop (𝓝 (B x)) :=
    (((ContinuousLinearMap.apply ℝ E) x).continuous.tendsto B).comp hb
  intro x y
  exact tendsto_nhds_unique_of_eventuallyEq ((he x).inner tendsto_const_nhds)
    (tendsto_const_nhds.inner (he y)) (.of_forall fun n => run_symm h n x y)

theorem square_sub (h : SymmetricOp A) (ha : ‖A‖ ≤ 1) : ‖1 - A*A‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  have he : ‖A (A x)‖ ≤ ‖A x‖ := (A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  simp only [sub_apply,one_apply_eq_self,
    mul_apply_eq_comp,one_mul]
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,← h,real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (A (A x))]

theorem minus_symm (h : SymmetricOp A) : SymmetricOp ⇑(1-A : E →L[ℝ] E) := by
  intro x y
  simp only [sub_apply,one_apply_eq_self,
    inner_sub_left,inner_sub_right,h x y]

theorem root [CompleteSpace E] (h : SymmetricOp A) (ha : ‖A‖ ≤ 1) :
    ∃ R : E →L[ℝ] E, SymmetricOp R ∧ (∀ x, 0 ≤ ⟪R x,x⟫) ∧ R*R = A*A ∧
      ∀ S, Commute S A → Commute S R := by
  let C := 1-A*A
  have hc := square_sub h ha
  obtain ⟨B,hb⟩ := converges hc
  have hC : SymmetricOp C := minus_symm (A := A*A) (fun x y => by
    simp only [mul_apply_eq_comp,h _ _])
  refine ⟨1-B,minus_symm (limit_symm hC hb),?_,?_,?_⟩
  · have hh : ‖B‖ ≤ 1 := le_of_tendsto hb.norm (.of_forall fun n => (run_le hc n).trans (major_le n))
    intro x
    have hu := (B.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hh)
    have ht := (le_abs_self _).trans ((abs_real_inner_le_norm (B x) x).trans
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _)))
    rw [sub_apply,one_apply_eq_self,inner_sub_left,
      real_inner_self_eq_norm_sq,sq]
    exact sub_nonneg.mpr ht
  · have he : B = (1/2:ℝ) • (C + B*B) :=
      tendsto_nhds_unique (hb.comp (tendsto_add_atTop_nat 1))
        (((hb.mul hb).const_add C).const_smul _)
    have hh : B+B = 1-A*A+B*B := by
      change B+B = C+B*B
      rw [← two_smul ℝ B]
      conv_lhs => arg 2; rw [he]
      rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul]
    rw [sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one]
    rw [show 1-B-(B-B*B) = 1-(B+B)+B*B by abel,hh]
    abel
  · intro S hs
    exact (Commute.one_right S).sub_right
      (limit_comm ((Commute.one_right S).sub_right (hs.mul_right hs)) hb)

end
end Multiplicity.Cutoff


