import Positioning.Layers.Fibres

/-!
Square the pairing on a block of the bad part. Two points in the
same child are charged to a single transition. Distinct children
will be compared by their displacement.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable (c : X → Y) (f : X → ℝ)

def far (z : X × X) : ℝ := if c z.1 = c z.2 then 0 else f z.1 * f z.2

def near (σ : Equiv.Perm X) (x y : X) :=
  f x ^ 2 * f y ^ 2 * flag (c (σ x) = c y)

theorem near_pos (σ : Equiv.Perm X) (x y : X) : 0 ≤ near c f σ x y := by
  unfold near flag
  split <;> positivity

def twice (σ : Equiv.Perm X) : Equiv.Perm (X × X) := Equiv.prodCongr σ σ

theorem pair_square (σ : Equiv.Perm X) (x z : X)
    (h : f x ≠ 0 → f z ≠ 0 → f (σ x) ≠ 0 → f (σ z) ≠ 0 →
      (c (σ x) = c (σ z) ↔ c x = c z)) :
    f x * f (σ x) * (f z * f (σ z)) ≤
      far c f (x,z) * far c f (twice σ (x,z)) +
        (near c f σ x (σ z) + near c f σ z (σ x))/2 := by
  have hn := div_nonneg (add_nonneg (near_pos c f σ x (σ z)) (near_pos c f σ z (σ x)))
    (by norm_num : (0:ℝ) ≤ 2)
  by_cases hu : f x ≠ 0 ∧ f z ≠ 0 ∧ f (σ x) ≠ 0 ∧ f (σ z) ≠ 0
  · have he := h hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
    by_cases hc : c x = c z
    · have ha := he.mpr hc
      simp only [far,ite_eq_left hc,zero_mul,zero_add,near,flag_true ha,flag_true ha.symm,mul_one]
      nlinarith only [sq_nonneg (f x * f (σ z) - f z * f (σ x))]
    · have ha := mt he.mp hc
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right hn)
      simp only [far,twice,Equiv.prodCongr_apply,Prod.map,ite_eq_right hc,ite_eq_right ha]
      ring
  · push Not at hu
    unfold far twice
    simp only [Equiv.prodCongr_apply]
    by_cases hx : f x = 0
    · simp [hx,hn]
    by_cases hz : f z = 0
    · simp [hz,hn]
    by_cases ha : f (σ x) = 0
    · simp [ha,hn]
    simp [hu hx hz ha,hn]

variable [Fintype X]

theorem square_bound (σ : Equiv.Perm X)
    (h : ∀ x z, f x ≠ 0 → f z ≠ 0 → f (σ x) ≠ 0 → f (σ z) ≠ 0 →
      (c (σ x) = c (σ z) ↔ c x = c z)) :
    (∑ x, f x * f (σ x))^2 ≤
      (∑ p, far c f p * far c f (twice σ p)) + ∑ x, ∑ y, near c f σ x y := by
  rw [sq,sum_mul_sum]
  refine (sum_le_sum fun x _ => sum_le_sum fun z _ => pair_square c f σ x z (h x z)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul]
  have he (x : X) := Equiv.sum_comp σ (near c f σ x)
  rw [sum_comm (f := fun x z => near c f σ z (σ x))]
  simp only [he]
  exact le_of_eq (by ring)

end
end Multiplicity.Layers

