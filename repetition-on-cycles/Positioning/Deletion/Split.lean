import Positioning.Models.Projection
import Positioning.Quasirandom.Representation

/-! Split a test vector into the range and the kernel of one
projection. The total off-diagonal error is bounded directly
by the commutator norm. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]

variable (π : Rep V E) (D : Subgroup V) (x : E)

theorem sub (x y : E) :
    project π D (x-y) = project π D x - project π D y := by
  simp only [project,LocalMix.proj,map_sub,avg_sub]

theorem pythagoras : ‖project π D x‖^2 + ‖x - project π D x‖^2 = ‖x‖^2 := by
  have he := proj_symm π D x (project π D x)
  rw [proj_twice,real_inner_self_eq_norm_sq] at he
  rw [norm_sub_sq_real,← he]
  ring

theorem split (T : E → E) (ht : ∀ u v, T (u-v) = T u - T v)
    {η : ℝ} (hc : ‖T (project π D x) - project π D (T x)‖ ≤ η * ‖x‖) :
    |⟪x,T x⟫ - (⟪project π D x,T (project π D x)⟫ +
      ⟪x - project π D x,T (x - project π D x)⟫)| ≤ 2*η*‖x‖^2 := by
  let y := project π D x
  let z := T y - project π D (T x)
  have he : ⟪x,T x⟫ - (⟪y,T y⟫ + ⟪x-y,T (x-y)⟫) = ⟪x-y,z⟫ - ⟪y,z⟫ := by
    unfold z y
    have hh := proj_symm π D (project π D x) (T x)
    rw [proj_twice] at hh
    simp only [ht,inner_sub_left,inner_sub_right,← hh,← proj_symm]
    ring
  have hu (v : E) (hv : ‖v‖ ≤ ‖x‖) : |⟪v,z⟫| ≤ η*‖x‖^2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul hv hc (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  rw [he]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (hu _ (proj_sub π D x)) (hu _ (proj_bound π D x))).trans_eq (by ring)

def Commutes (ρ : Rep G E) := ∀ g x, project π D (ρ g x) = ρ g (project π D x)

def Near (A : Subgroup V) (η : ℝ) :=
  ∀ x, ‖project π A (project π D x) - project π D (project π A x)‖ ≤ η * ‖x‖

omit [Fintype G] in
theorem commute_bot (ρ : Rep G E) : Commutes π ⊥ ρ := by
  intro g y
  rw [proj_bot,proj_bot]

theorem near_bot {η : ℝ} (he : 0 ≤ η) : Near π D ⊥ η := by
  intro y
  rw [proj_bot,proj_bot,sub_self,norm_zero]
  exact mul_nonneg he (norm_nonneg _)

end
end Multiplicity.Deletion

