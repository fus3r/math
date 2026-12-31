import Positioning.Transfer.Reindex
import Positioning.Alphabet.AlphabetDensity

/-! The pushforward of independent raw coordinates is uniform on the
two symmetric forms and the vector. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

theorem uniform_add {X Y : Type} [AddGroup X] [AddGroup Y] [Fintype X] [Fintype Y]
    (f : X →+ Y) (hf : Function.Surjective f) : Draw.Uniform f := by
  intro g
  have he (y : Y) : (𝔼 x, g (f x + y)) = 𝔼 x, g (f x) := by
    obtain ⟨z,rfl⟩ := hf y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => (congrArg g (map_add f x z)).symm
  have ht (x : X) : (𝔼 y, g (f x + y)) = 𝔼 y, g y := Cayley.mean_perm (Equiv.addLeft _) _
  have hh := expect_comm (s := (univ : Finset X)) (t := (univ : Finset Y))
    (fun x y => g (f x + y))
  simpa only [he,ht,Fintype.expect_const] using hh.symm

def symmetric (p : ℕ) [Fact p.Prime] (e : N ≃ Fin n) :
    Triple N (ZMod p) →ₗ[ZMod p] Raw n p :=
  ((sym (ZMod p) (Fin n)).comp (push (inc (ZMod p) e))).codRestrict _
    (fun _ => ⟨Matrix.isSymm_add_transpose_self _,Matrix.isSymm_add_transpose_self _⟩)

omit [DecidableEq N] in
theorem symmetric_val (e : N ≃ Fin n) (x : Triple N (ZMod p)) :
    (symmetric p e x).val = push (inc (ZMod p) e) (sym (ZMod p) N x) :=
  (Frames.push_sym _ _).symm

theorem onto (hp : 2 < p) (e : N ≃ Fin n) : Function.Surjective (symmetric p e) := by
  have hn : (2 : ZMod p) ≠ 0 := by
    simpa using (char_ok (F := ZMod p) hp 2 (by decide) le_rfl)
  intro x
  have hs (a : Mat (Fin n) (ZMod p)) (ha : a.IsSymm) :
      (2 : ZMod p)⁻¹ • a + ((2 : ZMod p)⁻¹ • a)ᵀ = a := by
    rw [Matrix.transpose_smul,ha.eq,← add_smul,← two_mul,mul_inv_cancel₀ hn,one_smul]
  let y := (x.val.1,(2 : ZMod p)⁻¹ • x.val.2.1,(2 : ZMod p)⁻¹ • x.val.2.2)
  refine ⟨push (inc (ZMod p) e.symm) y,Subtype.ext ?_⟩
  change sym (ZMod p) (Fin n) (push (inc (ZMod p) e) (push (inc (ZMod p) e.symm) y)) = _
  rw [undo,Frames.sym_apply]
  exact Prod.ext rfl (Prod.ext (hs _ x.property.1) (hs _ x.property.2))

theorem uniform (hp : 2 < p) (e : N ≃ Fin n) : Draw.Uniform (symmetric p e) :=
  uniform_add (symmetric p e).toAddMonoidHom (onto hp e)

end
end Multiplicity.Transfer

