import Positioning.Frames.Mask

/-!
Glue a different rectangular readout on each label and projected
word. In particular a lone occurrence can be assigned arbitrarily.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable [Fintype J] {D : Pattern A B I J} (hb : Even (Fintype.card B))

include hb in
theorem patch {z : Readout J C → F}
    (h : ∀ t, ∃ w ∈ space D C F, ∀ j, key D j = key D t → ∀ i, z (j,i) = w (j,i)) :
    z ∈ space D C F := by
  let s := univ.image (key D)
  have he : z = ∑ k ∈ s, select D k z := by
    funext ⟨j,i⟩
    rw [Finset.sum_apply]
    simp only [select,sum_ite_eq,ite_eq_left (show key D j ∈ s from mem_image_of_mem _ (mem_univ _))]
  rw [he]
  refine Submodule.sum_mem _ ?_
  intro k hk
  obtain ⟨t,_,rfl⟩ := mem_image.mp hk
  obtain ⟨w,hw,hh⟩ := h t
  have he' : select D (key D t) z = select D (key D t) w := by
    funext ⟨j,i⟩
    simp only [select]
    split
    · exact hh _ ‹_› _
    · rfl
  rw [he']
  exact select_mem hb D hw t

def Isolated (D : Pattern A B I J) (t : J) := ∀ j, key D j = key D t → j = t

def Variation (D : Pattern A B I J) (P : Params A B I N F) (v : J → Triple (B × N) F) :=
  ∀ t, Isolated D t ∨ ∃ g : Mat (B × N) F, ∀ j, key D j = key D t →
    v j = push g (moved D P j)

omit [Fintype J] in
theorem prescribe (D : Pattern A B I J) (P : Params A B I N F) (t : J)
    (x : Triple (B × N) F) : ∃ Q : Params A B I N F, moved D Q t = x := by
  let g := act P.1 (D.op t)
  refine ⟨(P.1,fun _ => push (g⁻¹).val x),?_⟩
  change push g.val (push (g⁻¹).val x) = _
  rw [push_mul,← SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,push_one]

include hb in
theorem Variation.attain {P : Params A B I N F} {v : J → Triple (B × N) F}
    (h : Variation D P v) (V : Matrix C (B × N) F) :
    (fun ji => encode (push V (v ji.1)) ji.2) ∈ space D C F := by
  apply patch hb
  intro t
  rcases h t with ht|⟨g,hg⟩
  · obtain ⟨Q,hQ⟩ := prescribe D P t (v t)
    refine ⟨_,reachable D Q V,fun j hj i => ?_⟩
    rw [ht j hj,← hQ]; rfl
  · refine ⟨_,reachable D P (V*g),fun j hj i => ?_⟩
    rw [hg _ hj,push_mul]; rfl

end
end Multiplicity.Frames

