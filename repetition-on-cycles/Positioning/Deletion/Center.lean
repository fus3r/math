import Positioning.Deletion.Split

/-! Center each shifted projection at its uniform core average.
The removed term is a squared norm. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]

variable (π : Rep V E) (D : Subgroup V) (ρ : Rep G E) (x : E)

def value (g : G) := ⟪x,project π D (ρ g x)⟫

def fluctuation (g : G) := value π D ρ x g - 𝔼 b, value π D ρ x b

omit [Fintype G] in
theorem value_proj (h : Commutes π D ρ) (g : G) :
    value π D ρ x g = ⟪project π D x,ρ g (project π D x)⟫ := by
  rw [value,← h,proj_symm,proj_twice]

theorem fluctuation_proj (h : Commutes π D ρ) (g : G) :
    fluctuation π D ρ x g = residual ρ (project π D x) g := by
  simp only [fluctuation,value_proj π D ρ x h,Quasirandom.residual]

theorem fluctuation_bot (g : G) : fluctuation π ⊥ ρ x g = residual ρ x g := by
  simp only [fluctuation,value,proj_bot,Quasirandom.residual]

theorem positive (h : Commutes π D ρ) : 0 ≤ 𝔼 b, value π D ρ x b := by
  let y := project π D x
  have he (g) : (𝔼 b, ⟪ρ g y,ρ b y⟫) = 𝔼 b, value π D ρ x b := by
    refine Fintype.expect_equiv (Equiv.mulLeft g⁻¹) _ _ fun b => ?_
    rw [action_inner,value_proj _ _ _ _ h]
    rfl
  have hu := sq_nonneg ‖avg (fun g => ρ g y)‖
  rw [avg_sq] at hu
  simpa only [he,Fintype.expect_const] using hu

variable {η : ℝ} (A : Subgroup V)

omit [Fintype G] in
theorem value_split (h : Commutes π D ρ) (hc : Near π D A η) (g : G) :
    |value π A ρ x g - (value π A ρ (project π D x) g +
      value π A ρ (x - project π D x) g)| ≤ 2*η*‖x‖^2 := by
  refine split π D x (fun y => project π A (ρ g y))
    (fun u v => by rw [map_sub,sub]) ?_
  rw [← h]
  exact (hc (ρ g x)).trans_eq (by rw [(ρ g).norm_map])

theorem fluctuation_split (h : Commutes π D ρ) (hc : Near π D A η) (g : G) :
    |fluctuation π A ρ x g - (fluctuation π A ρ (project π D x) g +
      fluctuation π A ρ (x - project π D x) g)| ≤ 4*η*‖x‖^2 := by
  have ha := value_split π D ρ x A h hc
  have hb := expect_abs ha
  rw [expect_sub_distrib,expect_add_distrib] at hb
  unfold fluctuation
  rw [sub_add_sub_comm,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (ha g) hb).trans_eq (by ring))

end
end Multiplicity.Deletion


