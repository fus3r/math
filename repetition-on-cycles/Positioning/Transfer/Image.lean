import Positioning.Transfer.Labels

/-! The projected term uses the entire private subgroup for the
label, including the symmetric inputs that fail admissibility. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

variable (e : N ≃ Fin n)

theorem image_local (M : ℕ) (hp : 2 < p) (i : Label n p) :
    (Frames.localGroup (2*M) N p i).map (words (2*M) (Label n p) p e) = H M n p i := by
  rw [Frames.localGroup,MonoidHom.map_closure,H]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(symmetric p e x).property,(image_entry e M i x).symm⟩
  rintro _ ⟨v,hv,rfl⟩
  let w : Raw n p := ⟨v,hv⟩
  obtain ⟨x,hx⟩ := onto hp e w
  refine ⟨_,Set.mem_range_self x,?_⟩
  rw [image_entry,hx]

theorem image_part (M : ℕ) (hp : 2 < p) (i : Label n p) :
    ((full (2*M) (Label n p) p e).comp (localPart (2*M) N p i).subtype).range =
      (Cayley.inc (coreAction M n p) (H M n p i)).range := by
  rw [MonoidHom.range_comp,Subgroup.range_subtype,localPart,Subgroup.map_map]
  have he : (full (2*M) (Label n p) p e).comp (embed (2*M) (Label n p) N p) =
      (embed (2*M) (Label n p) (Fin n) p).comp (words (2*M) (Label n p) p e) :=
    MonoidHom.ext fun x => by rw [MonoidHom.comp_apply,full,embed,SemidirectProduct.map_inl]; rfl
  rw [he,← Subgroup.map_map,image_local e M hp,Cayley.inc,MonoidHom.range_comp,
    Subgroup.range_subtype]

end
end Multiplicity.Transfer

