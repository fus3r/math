import Positioning.FixedCayley.Spectral

/-! Positive resolvents and the exact clipped denominator. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module Ring
open scoped InnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype I]

def gap (z : ℝ) (A : Op E) := z • (1 : Op E) - A

@[simp] theorem form_gap (z : ℝ) (A : Op E) (x : E) :
    form (gap z A) x = z * ‖x‖^2 - form A x := by simp [gap]

theorem gap_lower {A : Op E} {t : ℝ} (h : Upper A t) (z : ℝ) : Lower (gap z A) (z-t) := by
  intro x
  rw [form_gap, sub_mul]
  exact sub_le_sub_left (h x) _

theorem inverse_of_both {R : Type} [MonoidWithZero R] {a b : R} (h : a*b = 1) (g : b*a = 1) :
    inverse a = b :=
  inverse_unit (⟨a,b,h,g⟩ : Rˣ)

theorem diag_unit (e : OrthonormalBasis I ℂ E) {f : I → ℝ} (hf : ∀ i, f i ≠ 0) :
    IsUnit (diag e f) ∧ inverse (diag e f) = diag e (fun i => (f i)⁻¹) := by
  have ha : diag e f * diag e (fun i => (f i)⁻¹) = 1 := by
    rw [diag_mul]
    simp only [mul_inv_cancel₀ (hf _),diag_one]
  have hb : diag e (fun i => (f i)⁻¹) * diag e f = 1 := by
    rw [diag_mul]
    simp only [inv_mul_cancel₀ (hf _),diag_one]
  exact ⟨⟨⟨_,_,ha,hb⟩,rfl⟩,inverse_of_both ha hb⟩

variable [FiniteDimensional ℂ E] {A : Op E} {b z w : ℝ}

theorem gap_sa (hA : IsSelfAdjoint A) (z : ℝ) : IsSelfAdjoint (gap z A) :=
  ((IsSelfAdjoint.all z).smul (IsSelfAdjoint.one _)).sub hA

theorem inverse_sa (hA : IsSelfAdjoint A) : IsSelfAdjoint (inverse A) := by
  rw [isSelfAdjoint_iff, ← inverse_star,hA.star_eq]

theorem lower_unit (hA : IsSelfAdjoint A) (hb : 0 < b) (h : Lower A b) : IsUnit A := by
  have he (i : Dim E) : eigenVal hA i ≠ 0 := (hb.trans_le (eigen_ge hA h i)).ne'
  exact (eigen_diag hA) ▸ (diag_unit (eigenBasis hA) he).1

theorem inverse_bound (hA : IsSelfAdjoint A) (hb : 0 < b) (h : Lower A b) :
    ‖inverse A‖ ≤ b⁻¹ := by
  have he (i : Dim E) := hb.trans_le (eigen_ge hA h i)
  have heq := (diag_unit (eigenBasis hA) (fun i => (he i).ne')).2
  rw [eigen_diag] at heq
  rw [heq]
  apply diag_norm _ _ (by positivity)
  intro i
  rw [abs_of_pos (inv_pos.mpr (he i)), inv_le_inv₀ (he i) hb]
  exact eigen_ge hA h i

omit [FiniteDimensional ℂ E] in
theorem unit_apply_inverse (h : IsUnit A) (x : E) : A (inverse A x) = x := by
  rw [← mul_apply_eq_comp,mul_inverse_cancel _ h,one_apply_eq_self]

omit [FiniteDimensional ℂ E] in
theorem inverse_apply_unit (h : IsUnit A) (x : E) : inverse A (A x) = x := by
  rw [← mul_apply_eq_comp,inverse_mul_cancel _ h,one_apply_eq_self]

theorem inverse_diff {R : Type} [Ring R] {X Y : R} (hX : IsUnit X) (hY : IsUnit Y) :
    inverse X - inverse Y = inverse X * (Y-X) * inverse Y := by
  rw [mul_sub, inverse_mul_cancel _ hX, sub_mul, mul_assoc, mul_inverse_cancel _ hY,
    mul_one,one_mul]

/-- Clipped denominator, before inversion. -/
def clip (hA : IsSelfAdjoint A) (z w : ℝ) :=
  diag (eigenBasis hA) fun i => max w (z-eigenVal hA i)

variable (hA : IsSelfAdjoint A)
theorem clip_sa (z w : ℝ) : IsSelfAdjoint (clip hA z w) := diag_sa _ _
theorem clip_width (z w : ℝ) : Lower (clip hA z w) w :=
  diag_lower _ _ fun _ => le_max_left _ _

theorem clip_unit (z : ℝ) (hw : 0 < w) : IsUnit (clip hA z w) :=
  lower_unit (clip_sa hA z w) hw (clip_width hA z w)

theorem clip_inverse_bound (z : ℝ) (hw : 0 < w) : ‖inverse (clip hA z w)‖ ≤ w⁻¹ :=
  inverse_bound (clip_sa hA z w) hw (clip_width hA z w)

theorem clip_diag (z : ℝ) (hw : 0 < w) : inverse (clip hA z w) =
    diag (eigenBasis hA) fun i => (max w (z-eigenVal hA i))⁻¹ :=
  (diag_unit _ fun _ => (hw.trans_le (le_max_left _ _)).ne').2

theorem gap_diag (z : ℝ) :
    gap z A = diag (eigenBasis hA) (fun i => z - eigenVal hA i) := by
  rw [← diag_sub (eigenBasis hA) (fun _ => z) (eigenVal hA), diag_const,eigen_diag,gap]

theorem clip_gap (z w : ℝ) (x : E) :
    form (gap z A) x ≤ form (clip hA z w) x := by
  rw [gap_diag hA]
  exact diag_mono _ _ _ (fun _ => le_max_right _ _) x

theorem clip_eq_gap (h : Upper A (z-w)) : clip hA z w = gap z A := by
  rw [gap_diag hA, clip]
  congr 1
  funext i
  exact max_eq_right (by linarith [eigen_le hA h i])

theorem clip_cut (z w : ℝ) :
    clip hA z w * cut hA (z-w) = w • cut hA (z-w) := by
  rw [clip,cut,diag_mul,diag_smul]
  congr 1
  funext i
  split
  next hi => rw [max_eq_left (by linarith)]
  next => rw [mul_zero,mul_zero]

theorem cut_clip (z w : ℝ) :
    cut hA (z-w) * clip hA z w = w • cut hA (z-w) := by
  have hh := congrArg star (clip_cut hA z w)
  rwa [star_mul,star_smul,star_trivial w,(clip_sa _ _ _).star_eq,(cut_sa _ _).star_eq] at hh

theorem clip_split (z w : ℝ) : clip hA z w - gap z A =
    cut hA (z-w) * (A - (z-w) • (1 : Op E)) * cut hA (z-w) := by
  have ht : A - (z-w) • (1 : Op E) =
      diag (eigenBasis hA) (fun i => eigenVal hA i - (z-w)) := by
    rw [← diag_sub (eigenBasis hA) (eigenVal hA) (fun _ => z-w),diag_const,eigen_diag]
  rw [ht, gap_diag hA, clip,cut,diag_sub,diag_mul,diag_mul]
  congr 1
  funext i
  split
  next hi => rw [max_eq_left (by linarith)]; ring
  next hi => rw [max_eq_right (by linarith)]; ring

end
end FixedCayley
