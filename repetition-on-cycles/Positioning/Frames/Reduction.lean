import Positioning.Frames.Space

/-! Block words and observations commute with change of coefficients,
in particular reduction of integral evaluations modulo p. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable {R : Type} [CommRing R] (φ : F →+* R)

theorem sl_map (g : SpecialLinearGroup N F) :
    (SpecialLinearGroup.map φ g).val = g.val.map φ := rfl

omit [Fintype M] [Fintype N] [DecidableEq N] in
theorem map_inc (e : N → M) : (inc F e).map φ = inc R e := by
  ext i j
  simp [inc_apply,apply_ite φ]

theorem map_block (X : Bool → Mat N F) (s : Step B) :
    SpecialLinearGroup.map φ (block X s) = block (fun a => (X a).map φ) s := by
  have he (v) : (coeff X v).map φ = coeff (fun a => (X a).map φ) v := by
    cases v
    · exact Matrix.map_one φ (map_zero φ) (map_one φ)
    · rfl
  unfold block
  split
  · apply Subtype.ext
    rw [sl_map]
    simp only [shear,step,col,Matrix.map_add _ (map_add φ),
      Matrix.map_one _ (map_zero φ) (map_one φ),Matrix.map_mul,transpose_map,map_inc,he]
  · exact map_one _

def changeBase (P : Base A B N F) : Base A B N R :=
  (fun a => SpecialLinearGroup.map φ (P.1 a),fun b => (P.2 b).map φ)

theorem map_act (P : Base A B N F) (g : Op A B) :
    (act (changeBase φ P) g).val = (act P g).val.map φ := by
  have he : act (changeBase φ P) = (SpecialLinearGroup.map φ).comp (act P) := by
    apply FreeGroup.ext_hom
    rintro (a|s) <;> simp only [MonoidHom.comp_apply,act,FreeGroup.lift_apply_of,
      Sum.elim_inl,Sum.elim_inr,changeBase,map_block]
  rw [he]; rfl

def changeTriple (x : Triple N F) : Triple N R :=
  (φ ∘ x.1,x.2.1.map φ,x.2.2.map φ)

omit [DecidableEq N] in
theorem map_push (U : Matrix C N F) (x : Triple N F) :
    push (U.map φ) (changeTriple φ x) = changeTriple φ (push U x) := by
  have he : (U.map φ) *ᵥ (φ ∘ x.1) = φ ∘ (U *ᵥ x.1) := by
    ext i
    simp [mulVec,dotProduct,map_sum]
  simp [push,changeTriple,Matrix.map_mul,transpose_map,he]

def changeParams (P : Params A B I N F) : Params A B I N R :=
  (changeBase φ P.1,fun i => changeTriple φ (P.2 i))

theorem map_observed (D : Pattern A B I J) (P : Params A B I N F) (U : Matrix C (B × N) F) :
    observed D (changeParams φ P) (U.map φ) = φ ∘ observed D P U := by
  funext ⟨j,i⟩
  simp only [observed,changeParams,moved,map_act,map_push,Function.comp_apply]
  rcases i with c|⟨_|_,c,d⟩ <;> rfl

end
end Multiplicity.Frames

