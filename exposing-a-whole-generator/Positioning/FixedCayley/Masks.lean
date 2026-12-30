import Positioning.FixedCayley.Hilbert

/-! Orthogonal projections onto cones of words with a specified
initial letter. These projections also account for the unused letters
in the edge estimate. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace

def maskLinear (j : Symbol) : Tree →ₗ[ℂ] Tree where
  toFun x := ⟨fun w => if w.toWord.head? = some j then x w else 0,
    (lp.memℓp x).mono' fun w => by split <;> simp⟩
  map_add' x y := by
    ext w
    change (if _ then x w + y w else 0) = (if _ then x w else 0) + (if _ then y w else 0)
    split <;> simp
  map_smul' c x := by
    ext w
    change (if _ then c • x w else 0) = c • (if _ then x w else 0)
    split <;> simp

theorem maskLinear_apply (j : Symbol) (x : Tree) (w : Word) :
    maskLinear j x w = if w.toWord.head? = some j then x w else 0 := rfl

theorem maskLinear_symm (j : Symbol) (x y : Tree) :
    ⟪maskLinear j x,y⟫_ℂ = ⟪x,maskLinear j y⟫_ℂ := by
  refine (lp.hasSum_inner (maskLinear j x) y).unique
    ((lp.hasSum_inner (𝕜 := ℂ) x (maskLinear j y)).congr_fun ?_)
  intro w
  rw [maskLinear_apply,maskLinear_apply]
  split <;> simp

theorem maskLinear_sq (j : Symbol) (x : Tree) : maskLinear j (maskLinear j x) = maskLinear j x := by
  ext w
  simp only [maskLinear_apply]
  split <;> simp_all only

theorem maskLinear_bound (j : Symbol) (x : Tree) : ‖maskLinear j x‖ ≤ 1 * ‖x‖ := by
  have he : pair (maskLinear j x) x = ‖maskLinear j x‖^2 := by
    rw [← pair_self,pair,pair,← maskLinear_symm,maskLinear_sq]
  have h := pair_le (maskLinear j x) x
  rw [he] at h
  nlinarith [norm_nonneg x,norm_nonneg (maskLinear j x)]

def mask (j : Symbol) : TreeOp := (maskLinear j).mkContinuous 1 (maskLinear_bound j)

theorem mask_apply (j : Symbol) (x : Tree) (w : Word) :
    mask j x w = if w.toWord.head? = some j then x w else 0 := rfl

theorem mask_sa (j : Symbol) : IsSelfAdjoint (mask j) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (maskLinear_symm j)

theorem mask_sq (j : Symbol) : mask j * mask j = mask j :=
  ContinuousLinearMap.ext (maskLinear_sq j)

theorem mask_orth {j k : Symbol} (h : j ≠ k) : mask j * mask k = 0 := by
  ext x w
  rw [mul_apply_eq_comp,mask_apply,mask_apply]
  by_cases hj : w.toWord.head? = some j
  · rw [hj,ite_eq_left rfl,ite_eq_right (mt Option.some.inj h)]; rfl
  · rw [ite_eq_right hj]; rfl

theorem mask_root (j : Symbol) : mask j root = 0 := by
  ext w
  rw [mask_apply]
  by_cases hw : w = 1
  · simp [hw]
  rw [root,lp.single_apply_ne _ _ _ hw,ite_self]
  rfl

theorem proj_form {P : TreeOp} (hp : IsSelfAdjoint P) (he : P*P = P) (x : Tree) :
    form P x = ‖P x‖^2 := by
  rw [form_pair,← pair_self,← adj_pair hp,← mul_apply_eq_comp,he]

theorem proj_complement {P : TreeOp} (hp : IsSelfAdjoint P) (he : P*P = P) (x : Tree) :
    ‖x - P x‖^2 = ‖x‖^2 - form P x := by
  rw [← pair_self,pair_sub_left,pair_sub_right,pair_sub_right,pair_self,pair_self,
    pair_comm x (P x),← form_pair,← proj_form hp he]
  ring

theorem proj_root {P : TreeOp} (hp : IsSelfAdjoint P) (he : P*P = P) (hr : P root = 0)
    (x : Tree) : (pair x root)^2 ≤ ‖x‖^2 - form P x := by
  have hs := abs_pair_le (x-P x) root
  rw [pair_sub_left,adj_pair hp,hr,root_norm,mul_one] at hs
  have hz : pair x 0 = 0 := by simp [pair]
  rw [hz,sub_zero] at hs
  rw [← proj_complement hp he,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hs _

theorem proj_complement_sa {P : TreeOp} (hp : IsSelfAdjoint P) :
    IsSelfAdjoint (1-P) := (IsSelfAdjoint.one _).sub hp

theorem proj_complement_sq {P : TreeOp} (he : P*P = P) : (1-P)*(1-P) = 1-P := by
  rw [sub_mul,one_mul,mul_sub,mul_one,he,sub_self,sub_zero]

end
end FixedCayley
