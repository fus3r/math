import Positioning.Multiplicity.Orbit
import Positioning.Multiplicity.Scalar
import Positioning.Multiplicity.Blend

/-!
Applying the orbit inequality to even powers of the restricted walk.
The scalar expansion hypothesis uses the original shifts on the entire
alphabet. Deleted letters can be filled independently for the quotient.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Channel
variable {I : Type*} (ρ : Rep G E) (U : Channel G I) {n : ℕ}

theorem factor_path {H K : Subgroup G} {s : I → K}
    (hK : ∀ g : K, Preserves H (g : G))
    (hf : ∀ i, U.amp i ≠ 0 → ∃ d : H, U.step i = (d : G) * s i)
    (p : Path I n) (hp : U.cost p ≠ 0) :
    ∃ d : H, U.route p = (d : G) * (displacement s p : K) := by
  induction n with
  | zero => exact ⟨1,by simp [route,displacement,join]⟩
  | succ n ih =>
    rw [cost,Fin.prod_univ_succ] at hp
    obtain ⟨d,hd⟩ := hf _ (left_ne_zero_of_mul hp)
    obtain ⟨e,he⟩ := ih (fun i => p i.succ) (right_ne_zero_of_mul hp)
    let g : G := s (p 0)
    let v : H := ⟨g * (e : G) * g⁻¹,(hK _).conjugate e.property⟩
    refine ⟨d*v,?_⟩
    rw [route,join,hd,← show U.route (fun i : Fin n => p i.succ) =
      join (fun i : Fin n => U.step (p i.succ)) from rfl,he,
      show displacement s p = s (p 0) * displacement s (fun i : Fin n => p i.succ) by
        rw [displacement,join]; rfl, Subgroup.coe_mul,Subgroup.coe_mul]
    change d.val * g * (e.val * _) = d.val * (g*e.val*g⁻¹) * (g * _)
    group

variable [Fintype I]

theorem product_pow (z : E) (n : ℕ) :
    (U.op ρ)^[n] z = product ρ (fun _ : Fin n => U) z := by
  induction n generalizing z with
  | zero => simp [product,join,avg_unique]
  | succ n ih =>
    rw [Function.iterate_succ_apply,product_step,ih]
    rfl

theorem even_energy (hs : SymmetricOp (U.op ρ)) (z : E) (n : ℕ) :
    ‖(U.op ρ)^[n] z‖^2 = 𝔼 p : Path I (2*n), U.cost p * ⟪z,ρ (U.route p) z⟫ := by
  rw [← real_inner_self_eq_norm_sq,hs.pow n,← Function.iterate_add_apply,← two_mul,
    product_pow,product,inner_avg]
  refine expect_congr rfl fun p _ => ?_
  rw [real_inner_smul_right,real_inner_comm,shift,inv_inv]
  rfl

variable [Nonempty I] [FiniteDimensional ℝ E]

theorem commuting (H K : Subgroup G) [Fintype H] [Fintype K]
    (stable : ∀ g : K, Preserves H (g : G)) (Z Z' : E →ₗ[ℝ] E)
    (ht : ∀ u v, ⟪Z u,v⟫ = ⟪u,Z' v⟫)
    (hZ : Intertwines ρ H Z) (hZ' : Intertwines ρ H Z')
    {x : E} (hx : ‖x‖ ≤ 1) (hz : ‖Z x‖ ≤ 1)
    {s : I → K} (hs : ∀ i, U.amp i ≠ 0 → ∃ d : H, U.step i = (d : G) * s i)
    (hu : SymmetricOp (U.op ρ)) {ε : ℝ} (hε : 0 ≤ ε) (he : Mixing s ε) (n : ℕ) :
    ‖(U.op ρ)^[n] (Z x)‖^4 ≤ Real.sqrt (𝔼 g : K, ‖Z' (ρ g (Z x))‖^2) + ε^(2*n) := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul,U.even_energy ρ hu]
  exact finite_commuting ρ H K stable Z Z' ht hZ hZ' hx hz (step := U.route)
    (s := displacement s) U.cost_bound (U.factor_path stable hs) (by positivity)
    ((he.power (2*n)).correlation_bound (by positivity))

end Channel

end
end Multiplicity

