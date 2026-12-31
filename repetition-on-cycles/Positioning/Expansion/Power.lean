import Positioning.Expansion.Gap
import Positioning.Selection.Mixing

/-! The inverse walk is the adjoint, so powering one fixed list of
free words gives both estimates required by the selection argument. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem adjoint (s : I → G) (f g : G → ℝ) :
    (𝔼 x, scalar (fun i => (s i)⁻¹) f x * g x) = 𝔼 x, f x * scalar s g x := by
  simp only [scalar,expect_mul,mul_expect]
  rw [expect_comm,expect_comm (s := (univ : Finset G))]
  apply expect_congr rfl
  intro i _
  exact Fintype.expect_equiv (Equiv.mulRight (s i)⁻¹) _ _ fun x => by
    simp only [Equiv.coe_mulRight,inv_mul_cancel_right]

theorem inverse {s : I → G} {ε : ℝ} (h : Mixing s ε) :
    Mixing (fun i => (s i)⁻¹) ε := by
  intro f hf
  let g := scalar (fun i => (s i)⁻¹) f
  have he : (𝔼 x, g x^2) = 𝔼 x, f x * scalar s g x := by
    simpa only [sq] using adjoint s f g
  have hp := expect_nonneg (s := univ) (fun x _ => sq_nonneg (f x))
  have hg := expect_nonneg (s := univ) (fun x _ => sq_nonneg (g x))
  rcases hg.eq_or_lt with hg'|hg'
  · change (𝔼 x, g x ^ 2) ≤ _
    rw [← hg']; positivity
  have ht := h g ((scalar_mean _ _).trans hf)
  apply le_of_mul_le_mul_right _ hg'
  rw [← sq,he]
  refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [← he]
  exact (mul_le_mul_of_nonneg_left ht hp).trans_eq (by ring)

theorem power {s : I → G} {ε δ : ℝ} (h : Mixing s ε) (he : 0 ≤ ε) (k : ℕ) (hk : ε^k ≤ δ) :
    Selection.Both (displacement s (n := k)) δ := by
  have ht : Mixing (displacement s (n := k)) δ := by
    intro f hf
    exact (h.power k f hf).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hk 2) (expect_nonneg fun _ _ => sq_nonneg _))
  exact ⟨ht,inverse ht⟩

omit [Fintype G] [Fintype I] [Nonempty I] in
theorem map_displacement {H : Type} [Group H] (φ : G →* H) (s : I → G)
    {k : ℕ} (p : Path I k) : φ (displacement s p) = displacement (φ ∘ s) p := by
  induction k with
  | zero => simp [displacement,join]
  | succ k ih =>
    simp only [displacement,join,map_mul,Function.comp_apply]
    exact congrArg (φ (s (p 0)) * ·) (ih (fun i => p i.succ))

end
end Multiplicity.Expansion

