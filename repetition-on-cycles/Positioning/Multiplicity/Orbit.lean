import Positioning.Multiplicity.Affinity
import Positioning.Multiplicity.Series

/-!
The finite argument for commuting letters. The private subgroup acts on
one test vector. Its orbit supplies the two copies of the covariance
coordinates in the Hellinger inequality.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {H K : Subgroup G} (ρ : Rep G E)

def privateOrbit (H : Subgroup G) (z : E) (h : H) := ρ h z

theorem private_permutation {g : G} (hg : Preserves H g) (d : H) :
    ∃ e : Equiv.Perm H, ∀ h : H, g * (e h : G) = h * (d : G) * g := by
  let e : Equiv.Perm H :=
    (Equiv.mulRight d).trans (Equiv.subtypeEquiv ((MulAut.conj g⁻¹).toEquiv)
      (fun a => by simpa [MulAut.conj_apply,transport] using (hg a).symm))
  refine ⟨e,fun h => ?_⟩
  change g * (MulAut.conj g⁻¹ (↑(h*d))) = _
  rw [MulAut.conj_apply,Subgroup.coe_mul,inv_inv]
  group

variable [Fintype H] {I : Type*} [Fintype I] {z : E}
    (D : Coordinates I (privateOrbit ρ H z))

theorem orbital_bound (hz : ‖z‖ ≤ 1) {g : G} (hg : Preserves H g) (d : H) :
    ⟪z,ρ (d*g) z⟫^2 ≤ D.affinity (ρ g) := by
  obtain ⟨e,he⟩ := private_permutation hg d
  have ha (h : H) : ⟪privateOrbit ρ H z h,ρ g (privateOrbit ρ H z (e h))⟫ =
      ⟪z,ρ (d*g) z⟫ := by
    rw [privateOrbit,privateOrbit,← action,he,mul_assoc,action,LinearIsometryEquiv.inner_map_map]
  have hi := D.hellinger (ρ g) e
  simp only [ha,Fintype.expect_const] at hi
  refine hi.trans (mul_le_of_le_one_right (D.aff_pos _) ?_)
  exact expect_bound fun h => by
    simpa [privateOrbit] using pow_le_one₀ (norm_nonneg z) hz (n := 2)

def Intertwines (H : Subgroup G) (Z : E →ₗ[ℝ] E) : Prop :=
  ∀ (h : H) (u : E), Z (ρ h u) = ρ h (Z u)

theorem orbital_shift (Z Z' : E →ₗ[ℝ] E) (ht : ∀ u v, ⟪Z u,v⟫ = ⟪u,Z' v⟫)
    (hZ : Intertwines ρ H Z) (hZ' : Intertwines ρ H Z') {x : E} (hx : ‖x‖ ≤ 1)
    (hz : Z x = z) {g : G} (hg : Preserves H g) :
    (D.affinity (ρ g))^2 ≤ ‖Z' (ρ g z)‖^2 := by
  have hx' : (𝔼 h, ‖privateOrbit ρ H x h‖^2) ≤ 1 :=
    expect_bound fun h => by simpa [privateOrbit] using pow_le_one₀ (norm_nonneg x) hx (n := 2)
  have he (h : H) : Z (privateOrbit ρ H x h) = privateOrbit ρ H z h := by
    rw [privateOrbit,hZ,hz,privateOrbit]
  refine (D.shifted _ _ _ ht hx' he).trans (expect_bound fun h => ?_)
  let a : H := ⟨g * (h : G) * g⁻¹,hg.conjugate h.property⟩
  have h' : g * (h : G) = (a : G) * g := by change _ = _ * g⁻¹ * g; group
  rw [privateOrbit,← action,h',action,hZ',LinearIsometryEquiv.norm_map]

variable [Fintype K] {T : Type*} [Fintype T] [Nonempty T]
    [FiniteDimensional ℝ E]

/-- Words deleted by a restriction retain zero weight. The expansion
hypothesis is on the original list of core words, including those deleted. -/
theorem finite_commuting (H K : Subgroup G) [Fintype H] [Fintype K]
    (stable : ∀ g : K, Preserves H (g : G))
    (Z Z' : E →ₗ[ℝ] E) (ht : ∀ u v, ⟪Z u,v⟫ = ⟪u,Z' v⟫)
    (hZ : Intertwines ρ H Z) (hZ' : Intertwines ρ H Z')
    {x : E} (hx : ‖x‖ ≤ 1) (hz : ‖Z x‖ ≤ 1)
    {step : T → G} {s : T → K} {a : T → ℝ} (ha : ∀ t, |a t| ≤ 1)
    (hs : ∀ t, a t ≠ 0 → ∃ d : H, step t = (d : G) * s t)
    {ε : ℝ} (hε : 0 ≤ ε) (he : Expands s ε) :
    (𝔼 t, a t * ⟪Z x,ρ (step t) (Z x)⟫)^2 ≤
      Real.sqrt (𝔼 g : K, ‖Z' (ρ g (Z x))‖^2) + ε := by
  let D := coordinates (privateOrbit ρ H (Z x))
  have hu : (𝔼 g : K, D.affinity (ρ g)) ≤ Real.sqrt (𝔼 g : K, ‖Z' (ρ g (Z x))‖^2) := by
    apply Real.le_sqrt_of_sq_le
    exact (Cayley.mean_sq _).trans (expect_le_expect fun g _ =>
      orbital_shift ρ D Z Z' ht hZ hZ' hx rfl (stable g))
  have hm : (∑ i, D.a i ^ 2) ≤ 1 := by
    rw [D.norm_sq]
    exact expect_bound fun h => by
      simpa [privateOrbit] using pow_le_one₀ (norm_nonneg (Z x)) hz (n := 2)
  refine (Cayley.mean_sq _).trans (le_trans ?_
    ((D.expand (ρ.comp K.subtype) he).trans
      (add_le_add hu (mul_le_of_le_one_right hε hm))))
  refine expect_le_expect fun t _ => ?_
  by_cases h : a t = 0
  · rw [h,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0)]
    apply Coordinates.aff_pos
  obtain ⟨d,hd⟩ := hs t h
  rw [hd,mul_pow]
  have ha' : a t^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ha t)
  exact (mul_le_of_le_one_left (sq_nonneg _) ha').trans (orbital_bound ρ D hz (stable _) d)


end
end Multiplicity

