import Positioning.Multiplicity.Commuting
import Positioning.Multiplicity.Prefix

/-!
The multiplier and its adjoint for a list of test values. Uniform core
averaging of adjoint energy separates the repeated slot from the other
pairs. The latter are tested against just one vector.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable (ρ : Rep G E) [Fintype L] (Y : L → G) (c : L → ℝ)

def multiplier : E →ₗ[ℝ] E where
  toFun := orbit ρ Y c
  map_add' x y := by simp only [orbit,map_add,smul_add,avg_add]
  map_smul' t x := by
    simp only [orbit,map_smul,RingHom.id_apply]
    simp_rw [smul_comm _ t,avg_smul]

theorem multiplier_eq (x : E) : multiplier ρ Y c x = orbit ρ Y c x := rfl

theorem multiplier_adj (x y : E) :
    ⟪multiplier ρ Y c x,y⟫ = ⟪x,multiplier ρ (fun l => (Y l)⁻¹) c y⟫ := by
  simp only [multiplier_eq,orbit,avg_inner,inner_avg,real_inner_smul_left,real_inner_smul_right,
    shift]

theorem intertwines {H : Subgroup G}
    (h : ∀ l, c l ≠ 0 → ∀ g ∈ H, Commute (Y l) g) :
    Intertwines ρ H (multiplier ρ Y c) := by
  intro g x
  rw [multiplier_eq,multiplier_eq,orbit,orbit,action_avg]
  refine avg_congr fun l => ?_
  by_cases hc : c l = 0
  · simp [hc]
  · rw [map_smul,← action,← action,(h l hc g g.property).eq]

def coreAverage (K : Subgroup G) [Fintype K] (y : G) (z : E) :=
  𝔼 g : K, ⟪z,ρ (transport g y) z⟫

variable (K : Subgroup G) [Fintype K]

theorem adj_energy (z : E) :
    (𝔼 g : K, ‖multiplier ρ (fun l => (Y l)⁻¹) c (ρ g z)‖^2) =
      𝔼 i, 𝔼 j, c i * c j * coreAverage ρ K (Y i * (Y j)⁻¹) z := by
  simp only [multiplier_eq,orbit,avg_sq,real_inner_smul_left,real_inner_smul_right]
  rw [switch_three]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [coreAverage,mul_expect]
  refine expect_congr rfl fun g _ => ?_
  rw [action_inner,inv_inv,← action,action_inner,← mul_assoc,← mul_assoc,mul_comm (c j) (c i)]
  rfl

variable [Nonempty L]

theorem adj_bound {z : E} (hz : ‖z‖ ≤ 1) (hc : ∀ l, |c l| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i j, i ≠ j → c i ≠ 0 → c j ≠ 0 →
      |coreAverage ρ K (Y i * (Y j)⁻¹) z| ≤ t) :
    (𝔼 g : K, ‖multiplier ρ (fun l => (Y l)⁻¹) c (ρ g z)‖^2) ≤
      1 / (Fintype.card L : ℝ) + t := by
  classical
  rw [adj_energy]
  refine expect_bound fun i => ?_
  have hi (j : L) : c i * c j * coreAverage ρ K (Y i * (Y j)⁻¹) z ≤
      (if i = j then 1 else 0) + t := by
    by_cases h0 : c i = 0
    · simp [h0]; split <;> positivity
    by_cases h1 : c j = 0
    · simp [h1]; split <;> positivity
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      ((mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans (hc _))).trans ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact (expect_abs (fun g : K => action_bound ρ _ hz hz)).trans (le_add_of_nonneg_right ht)
    · rw [ite_eq_right hij,zero_add]; exact h i j hij h0 h1
  refine (expect_le_expect (fun j _ => hi j)).trans ?_
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,sum_ite_eq_of_mem
    _ _ _ (mem_univ i)]


end
end Multiplicity

