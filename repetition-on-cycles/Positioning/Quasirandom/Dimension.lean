import Positioning.Quasirandom.Roots

/-! The eigenvalue of any equivariant operator on a nonfixed
eigenvector occurs on an orthonormal family of size p−1. -/
namespace Multiplicity.Quasirandom
open Expansion Elimination Finset Matrix Module
open ZMod (stdAddChar injective_stdAddChar)
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {N : Type} [Fintype N] [DecidableEq N] {p : ℕ} [Fact p.Prime]

theorem modes {u : E ≃ₗᵢ[ℂ] E} {x y : E} {a b : ZMod p}
    (hx : u x = stdAddChar a • x) (hy : u y = stdAddChar b • y)
    (h : a ≠ b) : ⟪x,y⟫_ℂ = 0 := by
  by_contra hn
  have he := u.inner_map_map x y
  rw [hx,hy,inner_smul_left,inner_smul_right] at he
  have h₀ := congrArg (stdAddChar a * ·) he
  rw [← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,AddChar.norm_apply,one_pow,
    Complex.ofReal_one,one_mul] at h₀
  exact h (injective_stdAddChar (mul_right_cancel₀ hn h₀.symm))

theorem dimension (hn : 3 ≤ Fintype.card N) (π : Unitary (SL N (ZMod p)) E)
    {A : E →ₗ[ℂ] E} (ha : ∀ g y, A (π g y) = π g (A y))
    {x : E} (h : ¬ ∀ g, π g x = x) {a : ℂ} (hx : A x = a • x) :
    ∃ z : (ZMod p)ˣ → E, Orthonormal ℂ z ∧ ∀ t, A (z t) = a • z t := by
  obtain ⟨i,j,hij,v,c,hc,y,hy,he,hu⟩ := character π h ha hx
  choose d hd using (dilate (F := ZMod p) hn hij)
  let z : (ZMod p)ˣ → E := fun t => π (d t) y
  have hm (t : (ZMod p)ˣ) : π (row hij v) (z t) = stdAddChar (t.val*c) • z t := by
    unfold z
    rw [← Expansion.action,hd,Expansion.action,hu,map_smul]
  refine ⟨z,⟨fun t => ?_,fun t s hts => modes (hm t) (hm s) ?_⟩,fun t => ?_⟩
  · exact ((π (d t)).norm_map y).trans hy
  · exact fun h => hts (Units.ext (mul_right_cancel₀ hc h))
  · unfold z
    rw [ha,he,map_smul]

end
end Multiplicity.Quasirandom

