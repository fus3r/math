import Positioning.Models.Block

/-! Quadratic-form and residual estimates used in the compression. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem quadratic_change {f : V → V} (hc : ∀ x, ‖f x‖ ≤ ‖x‖)
    (hs : ∀ x y, f (x-y) = f x - f y) (x y : V) :
    |⟪f x,x⟫ - ⟪f y,y⟫| ≤ (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have he : ⟪f x,x⟫ - ⟪f y,y⟫ = ⟪f (x-y),x⟫ + ⟪f y,x-y⟫ := by
    rw [hs,inner_sub_left,inner_sub_right]
    ring
  rw [he,add_mul,mul_comm ‖x‖]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))
  · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _))

theorem residual_change {f : V → V} (hc : ∀ x, ‖f x‖ ≤ ‖x‖)
    (hs : ∀ x y, f (x-y) = f x - f y) {a : ℝ} (ha : |a| ≤ 1) (x y : V) :
    ‖f y - a • y‖ ≤ ‖f x - a • x‖ + 2 * ‖x-y‖ := by
  have he : f y - a • y = (f x - a • x) - (f (x-y) - a • (x-y)) := by
    rw [hs,smul_sub]; abel
  rw [he,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (hc _) ?_)))
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) ha

theorem bad_size {x y w : V} {δ t a : ℝ} (hd : 0 < δ) (ht : 0 ≤ t) (ha : δ ≤ |a|)
    (hxy : ⟪x,y⟫ = ‖y‖^2) (hy : ‖y‖ ≤ 2) (hw : |⟪w,y⟫| ≤ t*4)
    (hr : ‖w - a • x‖ ≤ 3*t) : ‖y‖ ≤ Real.sqrt (10*t/δ) := by
  have h := (abs_real_inner_le_norm (w - a • x) y).trans
    (mul_le_mul hr hy (norm_nonneg _) (by positivity))
  rw [inner_sub_left,real_inner_smul_left,hxy] at h
  have he := (abs_sub_le_iff.mp h)
  have he' : |a * ‖y‖^2| ≤ 10*t := abs_le.mpr (by constructor <;> linarith [abs_le.mp hw])
  rw [abs_mul,abs_of_nonneg (sq_nonneg ‖y‖)] at he'
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hd,mul_comm]
  exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans he'

variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)

theorem walk_sub (x y : T.Point) : W.walk (x-y) = W.walk x - W.walk y := by
  simp only [walk,centered,map_sub,avg_sub]

theorem slots_sub [Fintype L] (x y : T.Point) : W.slots (x-y) = W.slots x - W.slots y := by
  simp only [slots,test,map_sub,avg_sub]

theorem block_smul (D : T.Place) (x : T.Point) (c : ℝ) :
    W.block D (c • x) = c • W.block D x := by
  rw [block,block,← avg_smul]
  apply avg_congr
  intro j
  unfold trim; split <;> simp

theorem check_smul [Fintype L] (D : T.Place) (x : T.Point) (c : ℝ) :
    W.check D (c • x) = c • W.check D x := by
  rw [check,check,← avg_smul]
  apply avg_congr
  intro j
  unfold surviving; split <;> simp

theorem slots_norm [Fintype L] [Nonempty L] (x : T.Point) : ‖W.slots x‖ ≤ ‖x‖ :=
  (norm_avg _).trans (expect_bound fun l => W.test_norm l x)

theorem check_norm [Fintype L] [Nonempty L] (D : T.Place) (x : T.Point) :
    ‖W.check D x‖ ≤ ‖x‖ := by
  refine (norm_avg _).trans (expect_bound fun l => ?_)
  rw [surviving]; split <;> simp

variable [Nonempty A] [Nonempty F] [Nonempty J]

theorem walk_norm (x : T.Point) : ‖W.walk x‖ ≤ ‖x‖ :=
  (norm_avg _).trans (expect_bound fun j => W.centered_norm j x)

theorem residual {a : ℝ} (ha : |a| ≤ 1) (x y : T.Point) :
    ‖W.walk y - a • y‖ ≤ ‖W.walk x - a • x‖ + 2 * ‖x-y‖ :=
  residual_change W.walk_norm W.walk_sub ha x y

end Sample

end
end Multiplicity.Models

