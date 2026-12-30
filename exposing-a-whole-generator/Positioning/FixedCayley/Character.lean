import Positioning.FixedCayley.Fibers
import Positioning.FixedCayley.Family
import Positioning.FixedCayley.Trace
import Mathlib.Tactic.Group
import Mathlib.RepresentationTheory.Character
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Character magnitudes from orthogonality and the centralizer bound. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {G : Type} [Group G] [Fintype G] {d : ℕ}

namespace Block
variable (W : Block G)

omit [Fintype G] in
theorem char_inverse (g : G) : W.rep.character g⁻¹ = star (W.rep.character g) := by
  change tr (op W.rep g⁻¹) = star (tr (op W.rep g))
  rw [inv_eq_adjoint W.unitary,tr_star]

theorem char_sum : ∑ g, ‖W.rep.character g‖ ^ 2 = (Fintype.card G:ℝ) := by
  classical
  have := W.irreducible
  have hp : (Nat.card G:ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let : Invertible (Nat.card G:ℂ) := invertibleOfNonzero hp
  have he := Representation.char_orthonormal W.rep W.rep
  rw [ite_eq_left (show Nonempty (W.rep.Equiv W.rep) from ⟨.refl _⟩),
    inv_mul_eq_one₀ hp,Nat.card_eq_fintype_card] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_natCast,he]
  apply sum_congr rfl
  intro g _
  rw [W.char_inverse,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  rfl

theorem char_bound [DecidableEq G] (g : G)
    (h : (univ.filter fun x => x*g = g*x).card ≤ d) :
    ‖W.rep.character g‖^2 ≤ d := by
  have hf (y : G) : (univ.filter fun x => x*g*x⁻¹ = y).card ≤ d := by
    apply fiber_from_point
    intro x hx
    have hx' := (mem_filter.mp hx).2
    refine le_trans (card_le_card_of_injOn (fun z => x⁻¹*z) ?_ ?_) h
    · intro z hz
      have hh := (mem_filter.mp hz).2.trans hx'.symm
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      calc
        x⁻¹*z*g = x⁻¹*(z*g*z⁻¹)*z := by group
        _ = _ := by rw [hh];group
    · exact (mul_right_injective _).injOn
  have he := weighted_fibers univ (fun x => x*g*x⁻¹) hf
    (fun z => ‖W.rep.character z‖^2) (fun _ => sq_nonneg _)
  simp only [W.char_sum,Representation.char_conj,sum_const,card_univ,nsmul_eq_mul] at he
  rw [mul_comm (d:ℝ)] at he
  exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr Fintype.card_pos)

end Block

end
end FixedCayley
