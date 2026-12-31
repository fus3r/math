import Positioning.LocalMix.Difference
import Positioning.LocalMix.Regular

/-! Uniform operator estimates by applying the quadratic estimate to
the difference of two independent samples. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open scoped RealInnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype G] [Fintype J] (π : Rep G E)

variable [Fintype I] [Nonempty I] {s : I → G} {ε : ℝ}

def mean (s : I → G) (v : E) := avg fun i => π (s i) v

omit [Fintype G] [Nonempty I] in
theorem mean_energy (s : I → G) (v : E) :
    ‖mean π s v‖^2 = 𝔼 i, ⟪v,π (diff s i) v⟫ := by
  rw [← univ_product_univ,expect_product,mean,avg_sq]
  simp only [action_inner,diff]

theorem uniform_pair (s : I → G) (v : E) :
    ⟪mean π s v,mean π id v⟫ = 𝔼 g, ⟪v,π g v⟫ := by
  have he (a : G) : (𝔼 g, ⟪v,π (a⁻¹*g) v⟫) = 𝔼 g, ⟪v,π g v⟫ :=
    Fintype.expect_equiv (Equiv.mulLeft a⁻¹) _ _ (fun _ => rfl)
  unfold mean
  rw [avg_inner]
  simp only [inner_avg,id,action_inner,he,Fintype.expect_const]

theorem deviation (s : I → G) (v : E) : ‖mean π s v - mean π id v‖^2 =
    (𝔼 i, ⟪v,π (diff s i) v⟫) - 𝔼 g, ⟪v,π g v⟫ := by
  rw [norm_sub_sq_real,mean_energy,← real_inner_self_eq_norm_sq (mean π id v),
    uniform_pair,uniform_pair]
  ring

def loss (p : ℕ) (ε : ℝ) (d : ℕ) := Real.sqrt (error p (ε^2) d)

theorem operator [FiniteDimensional ℝ E] (he : ∀ a : G, a^p = 1) (hs : Bias p s ε)
    {d : ℕ} (h : (⊤ : Subgroup G).lowerCentralSeries (d+1) = ⊥) (v : E) :
    ‖mean π s v - mean π id v‖ ≤ loss p ε d * ‖v‖ := by
  have hu := Real.le_sqrt_of_sq_le ((deviation π s v).trans_le
    ((le_abs_self _).trans (quadratic π he hs.diff h v)))
  rwa [Real.sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg v)] at hu

open Filter Topology

theorem error_limit {Ω : Type*} {l : Filter Ω} {r : Ω → ℕ} {u : Ω → ℝ}
    (hr : Tendsto r l atTop) (hu : Tendsto u l (𝓝 0)) (d : ℕ) :
    Tendsto (fun w => error (r w) (u w) d) l (𝓝 0) := by
  induction d with
  | zero => exact hu
  | succ d ih =>
    have ht := (tendsto_natCast_atTop_atTop.comp hr).const_div_atTop (1:ℝ)
    simpa only [error,advance,zero_add,Real.sqrt_zero,max_self,Function.comp_apply] using
      ih.max (ih.add ht).sqrt

theorem loss_limit {Ω : Type*} {l : Filter Ω} {r : Ω → ℕ} {u : Ω → ℝ}
    (hr : Tendsto r l atTop) (hu : Tendsto u l (𝓝 0)) (d : ℕ) :
    Tendsto (fun w => loss (r w) (u w) d) l (𝓝 0) := by
  simpa only [loss,Real.sqrt_zero] using
    (error_limit hr (u := fun w => u w ^ 2) (by simpa using hu.pow 2) d).sqrt

end
end Multiplicity.LocalMix
