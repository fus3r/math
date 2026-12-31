import Positioning.Multiplicity.Covariance

/-!
Bessel's inequality for uniformly sampled vectors and the two marginal
bounds for the overlap coefficients. Zero covariance rows are allowed.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I H F : Type*} [Fintype I] [Fintype H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem orthogonal_sum (a : I → H → ℝ)
    (h : ∀ i j, i ≠ j → (𝔼 u, a i u * a j u) = 0) (v : I → E) :
    (𝔼 u, ‖∑ i, a i u • v i‖^2) = ∑ i, (𝔼 u, a i u ^ 2) * ‖v i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc,expect_sum_comm,← expect_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · simp only [sq]
  · intro j _ hj
    rw [h _ _ hj.symm,zero_mul]
  · simp

theorem vector_bessel (a : I → H → ℝ)
    (ho : ∀ i j, i ≠ j → (𝔼 u, a i u * a j u) = 0)
    (hd : ∀ i, (𝔼 u, a i u ^ 2) ≤ 1) (x : H → E) :
    ∑ i, ‖avg (fun u => a i u • x u)‖^2 ≤ 𝔼 u, ‖x u‖^2 := by
  let v i := avg (fun u => a i u • x u)
  have he : (𝔼 u, ⟪∑ i, a i u • v i, x u⟫) = ∑ i, ‖v i‖^2 := by
    simp only [sum_inner, real_inner_smul_left,expect_sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have ht := inner_avg (fun u => a i u • x u) (v i)
    simp only [real_inner_smul_right] at ht
    rw [← ht]
    exact real_inner_self_eq_norm_sq _
  have hn := expect_nonneg (s := univ) (fun u _ => sq_nonneg ‖(∑ i, a i u • v i) - x u‖)
  simp only [norm_sub_sq_real,expect_add_distrib,expect_sub_distrib,← mul_expect, he,
    orthogonal_sum a ho] at hn
  have ha : (∑ i, (𝔼 u, a i u ^ 2) * ‖v i‖^2) ≤ ∑ i, ‖v i‖^2 :=
    sum_le_sum fun i _ => mul_le_of_le_one_left (sq_nonneg _) (hd i)
  change ∑ i, ‖v i‖^2 ≤ _
  linarith

namespace Coordinates
variable {z : H → E} (D : Coordinates I z)

theorem bessel (x : H → F) : ∑ i, ‖avg (fun u => D.d i u • x u)‖^2 ≤ 𝔼 u, ‖x u‖^2 :=
  vector_bessel D.d (fun _ _ => D.d_off) D.d_diagonal x

theorem scalar (x : H → ℝ) :
    ∑ i, (𝔼 u, D.d i u * x u)^2 ≤ 𝔼 u, x u ^ 2 := by
  simpa only [avg,smul_eq_mul,Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    Real.norm_eq_abs,sq_abs] using D.bessel x

def overlap (e : Equiv.Perm H) (i j : I) := 𝔼 u, D.d i u * D.d j (e u)

theorem col_sum (e : Equiv.Perm H) (j : I) : ∑ i, D.overlap e i j ^ 2 ≤ 1 := by
  refine (D.scalar (fun u => D.d j (e u))).trans ?_
  rw [Cayley.mean_perm e (fun u => D.d j u ^ 2)]
  exact D.d_diagonal j

theorem transpose (e : Equiv.Perm H) (i j : I) :
    D.overlap e i j = D.overlap e.symm j i := by
  refine Fintype.expect_equiv e _ _ fun u => ?_
  rw [Equiv.symm_apply_apply,mul_comm]

theorem row_sum (e : Equiv.Perm H) (i : I) : ∑ j, D.overlap e i j ^ 2 ≤ 1 := by
  simp_rw [D.transpose e]
  exact D.col_sum _ _

theorem overlap_bound (e : Equiv.Perm H) :
    ∑ i, ∑ j, D.a i * D.a j * D.overlap e i j ^ 2 ≤ ∑ i, D.a i ^ 2 := by
  have hr : ∑ i, ∑ j, D.a i^2 * D.overlap e i j ^ 2 ≤ ∑ i, D.a i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (D.row_sum e i)
  have hc : ∑ i, ∑ j, D.a j^2 * D.overlap e i j ^ 2 ≤ ∑ i, D.a i ^ 2 := by
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (sq_nonneg _) (D.col_sum e i)
  have hh (i j : I) : D.a i * D.a j * D.overlap e i j ^ 2 ≤
      (D.a i^2 * D.overlap e i j ^ 2 + D.a j^2 * D.overlap e i j ^ 2) / 2 := by
    linarith only [mul_nonneg (sq_nonneg (D.a i - D.a j)) (sq_nonneg (D.overlap e i j))]
  refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hh i j))).trans ?_
  simp only [← sum_div,sum_add_distrib]
  linarith

end Coordinates

end
end Multiplicity

