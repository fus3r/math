import Positioning.Models.Stabilizer
import Positioning.Ultra.Action

/-! Equivariance and the norm identities for invariant projections. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {G E : Type} [Group G] [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Rep G E) (D : Subgroup G) (x y : E)

def project := fun x : E => LocalMix.proj π D x

theorem proj_symm : ⟪project π D x,y⟫ = ⟪x,project π D y⟫ := by
  rw [project,project,LocalMix.proj,LocalMix.proj,avg_inner,inner_avg]
  exact Fintype.expect_equiv (Equiv.inv D) _ _ (fun g => Multiplicity.shift π (g:G) x y)

theorem proj_bound : ‖project π D x‖ ≤ ‖x‖ := by
  rw [project,LocalMix.proj]
  refine (norm_avg _).trans (expect_bound fun i => ?_)
  exact (LinearIsometryEquiv.norm_map _ _).le

theorem proj_invariant {g : G} (hg : g ∈ D) : π g (project π D x) = project π D x := by
  rw [project,LocalMix.proj,action_avg]
  exact avg_equiv (Equiv.mulLeft (⟨g,hg⟩ : D)) _ _ (fun a => (action π g a x).symm)

theorem proj_fix (h : ∀ g ∈ D, π g x = x) : project π D x = x := by
  exact (avg_congr fun g : D => h g g.property).trans (avg_const _)

theorem proj_twice : project π D (project π D x) = project π D x :=
  proj_fix π D _ (fun _ hg => proj_invariant π D x hg)

theorem proj_sub : ‖x - project π D x‖ ≤ ‖x‖ := by
  have he := proj_symm π D x (project π D x)
  rw [proj_twice,real_inner_self_eq_norm_sq] at he
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_sq_real,← he]
  nlinarith [sq_nonneg ‖project π D x‖]

theorem proj_move (g : G) : project π (move G g D) (π g x) = π g (project π D x) := by
  rw [project,project,LocalMix.proj,LocalMix.proj,action_avg,move_def]
  symm
  refine avg_equiv ((MulAut.conj g).subgroupMap D).toEquiv _ _ fun a => ?_
  change π g (π a x) = π (MulAut.conj g (a:G)) (π g x)
  rw [← action,← action,MulAut.conj_apply,inv_mul_cancel_right]

theorem proj_commute {g : G} (hg : g ∈ normalizer (D : Set G)) :
    project π D (π g x) = π g (project π D x) := by
  simpa only [move_eq.mpr hg] using proj_move π D x g

theorem proj_bot : project π ⊥ x = x := by
  apply proj_fix
  intro g hg
  rw [mem_bot.mp hg,map_one]
  rfl

end
end Multiplicity.Models


