import Positioning.Expansion.Fourier

/-! Spectral mass and the displacement of an additive translation
in terms of the distances of the character phases from one. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {p : ℕ} [Fact p.Prime] {W : Type} [AddCommGroup W] [Module (ZMod p) W] [Fintype W]

def gap (t : ZMod p) := ‖stdAddChar t - 1‖

namespace Abelian
variable (U : Abelian W G) (π : Unitary G E)

theorem orthogonal {ℓ d : Dual (ZMod p) W} (hne : ℓ ≠ d) (x y : E) :
    ⟪U.band π ℓ x,U.band π d y⟫_ℂ = 0 := by
  by_contra hh
  apply hne
  apply LinearMap.ext
  intro v
  have he := (π (U.map v)).inner_map_map (U.band π ℓ x) (U.band π d y)
  rw [U.mode,U.mode,inner_smul_left,inner_smul_right] at he
  have h₀ := congrArg (stdAddChar (ℓ v) * ·) he
  rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_apply,one_pow,
    Complex.ofReal_one,one_mul] at h₀
  exact injective_stdAddChar (mul_right_cancel₀ hh h₀.symm)

def mass (x : E) (ℓ : Dual (ZMod p) W) := ‖U.band π ℓ x‖^2

theorem parseval (x : E) : ∑ ℓ : Dual (ZMod p) W, U.mass π x ℓ = ‖x‖^2 := by
  apply Complex.ofReal_injective
  have hs (y : E) : ⟪y,y⟫_ℂ = (‖y‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K y
  rw [Complex.ofReal_sum,Complex.ofReal_pow,← hs]
  conv_rhs =>
    lhs
    rw [← U.sum_band (p := p) π x]
  rw [sum_inner]
  apply sum_congr rfl
  intro ℓ _
  conv_rhs =>
    rhs
    rw [← U.sum_band (p := p) π x]
  rw [inner_sum,sum_eq_single_of_mem ℓ (mem_univ _) (fun _ _ h => U.orthogonal π h.symm x x)]
  rw [mass,Complex.ofReal_pow,hs]

theorem band_move (ℓ : Dual (ZMod p) W) (x : E) (v : W) :
    U.band π ℓ (π (U.map v) x) = stdAddChar (ℓ v) • U.band π ℓ x := by
  rw [← U.mode π ℓ x v,band,band,_root_.map_smul,map_sum]
  apply congrArg (_ • ·)
  apply sum_congr rfl
  intro a _
  rw [_root_.map_smul,← action,← action,← U.add,← U.add,add_comm v]

theorem displacement (p : ℕ) [Fact p.Prime] [Module (ZMod p) W] (x : E) (v : W) :
    ‖π (U.map v) x - x‖^2 = ∑ ℓ : Dual (ZMod p) W, gap (ℓ v)^2 * U.mass π x ℓ := by
  rw [← U.parseval (p := p) π]
  apply sum_congr rfl
  intro ℓ _
  have he (z : ℂ) (y : E) : z • y - y = (z-1) • y := by rw [sub_smul,one_smul]
  simp only [mass,U.band_sub,U.band_move,gap,he,norm_smul,mul_pow]

end Abelian

end
end Multiplicity.Expansion

