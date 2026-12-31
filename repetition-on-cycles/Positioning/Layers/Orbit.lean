import Positioning.Layers.Count
import Positioning.Multiplicity.Scalar

/-!
Scalar core expansion on a finite permutation set. The nonconstant
estimate transfers by averaging translates of one function for each
point. On a sparse support the constant part costs at most its size
times the reciprocal of the smallest orbit.
-/
namespace Multiplicity.Layers
open Finset
open scoped BigOperators Classical
noncomputable section

variable {X Y I D K : Type*}

variable [Fintype X] [Group K] [Fintype K] (ρ : K →* Equiv.Perm X)

def lift (f : X → ℝ) (x : X) (k : K) := f (ρ k⁻¹ x)

theorem lift_mass (f : X → ℝ) : ∑ x, 𝔼 k, lift ρ f x k ^ 2 = mass f := by
  rw [← expect_sum_comm]
  exact (expect_congr rfl fun k _ => Equiv.sum_comp (ρ k⁻¹) (fun y => f y ^ 2)).trans
    (Fintype.expect_const (ι := K) _)

theorem lift_corr [Fintype I] (s : I → K) (f : X → ℝ) :
    ∑ x, correlation s (lift ρ f x) = 𝔼 i, edge (fun i => ρ (s i)) f i := by
  unfold correlation
  rw [← expect_sum_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := K) _)
  refine expect_congr rfl fun g _ => ?_
  rw [← expect_sum_comm]
  refine expect_congr rfl fun i _ => ?_
  unfold edge
  apply Fintype.sum_equiv (ρ (g*s i)⁻¹)
  intro x
  simp [lift,mul_comm]

variable [Fintype I] [Nonempty I] {s : I → K} {ε t : ℝ}

theorem orbit_bound (he : 0 ≤ ε) (hs : Mixing s ε) (ht : 0 ≤ t)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hu : ∀ x, f x ≠ 0 → Sparse ρ t x) :
    (𝔼 i, edge (fun i => ρ (s i)) f i) ≤ (ε + t*(support f).card) * mass f := by
  have hh := sum_le_sum (s := univ) (fun x _ => hs.correlation_bound he (lift ρ f x))
  rw [sum_add_distrib,← mul_sum,lift_mass,lift_corr,lift_corr] at hh
  refine hh.trans ?_
  rw [add_mul,add_comm]
  exact add_le_add_right (sparse_mean ht hf hu) _

end
end Multiplicity.Layers

