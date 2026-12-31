import Positioning.Frames.Combine

/-! The attainable observations form a linear subspace. Moreover a
finite collection of them can be read from just one evaluation, in
every sufficiently large block dimension. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

theorem observed_zero (D : Pattern A B I J) (P : Params A B I N F) :
    observed D P (0 : Matrix C (B × N) F) = 0 := by
  ext ⟨j,i⟩
  simp only [observed,push_zero]
  exact map_zero (extract F i)

def empty (A B I N F : Type) [CommRing F] [Fintype B] [DecidableEq B]
    [Fintype N] [DecidableEq N] : Params A B I N F := ((1,0),0)

theorem juxtapose (D : Pattern A B I J) (P : Params A B I N F) (Q : Params A B I M F) :
    ∃ R : Params A B I (N ⊕ M) F, ∀ (U : Matrix C (B × N) F) (V : Matrix C (B × M) F),
      ∃ W, observed D R W = observed D P U + observed D Q V :=
  combine D P Q Sum.inl_injective Sum.inr_injective (by simp)

def space (D : Pattern A B I J) (C F : Type) [CommRing F] :
    Submodule F (Readout J C → F) where
  carrier := attainable D C F
  zero_mem' := by
    have h := reachable D (empty A B I Unit F) (0 : Matrix C (B × Unit) F)
    rwa [observed_zero] at h
  add_mem' := by
    rintro _ _ ⟨N,_,_,P,U,rfl⟩ ⟨M,_,_,Q,V,rfl⟩
    obtain ⟨R,hR⟩ := juxtapose (C := C) D P Q
    obtain ⟨W,hW⟩ := hR U V
    exact hW ▸ reachable D R W
  smul_mem' := by
    rintro c _ ⟨N,_,_,P,U,rfl⟩
    refine ⟨N,_,_,(P.1,c • P.2),U,?_⟩
    funext j
    simp only [observed,moved,Pi.smul_apply,map_smul,encode_smul]

def Captures (D : Pattern A B I J) (P : Params A B I N F) (x : Readout J C → F) :=
  ∃ U, observed D P U = x

theorem packed (D : Pattern A B I J) (s : Finset (space D C F)) :
    ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (P : Params A B I N F),
      ∀ x ∈ s, Captures D P x.val := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit,_,_,empty A B I Unit F,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨M,_,_,Q,hQ⟩ := ih
    obtain ⟨N,_,_,P,U,hU⟩ := (show x.val ∈ attainable D C F from x.property)
    obtain ⟨R,hR⟩ := juxtapose (C := C) D P Q
    refine ⟨N ⊕ M,_,_,R,?_⟩
    rw [forall_mem_insert]
    constructor
    · obtain ⟨W,hW⟩ := hR U 0
      exact ⟨W,by rw [hW,observed_zero,add_zero,hU]⟩
    · intro y hy
      obtain ⟨V,hV⟩ := hQ y hy
      obtain ⟨W,hW⟩ := hR 0 V
      exact ⟨W,by rw [hW,observed_zero,zero_add,hV]⟩

theorem pack_large (D : Pattern A B I J) (s : Finset (space D C F)) :
    ∃ r : ℕ, ∀ (M : Type) [Fintype M] [DecidableEq M], r ≤ Fintype.card M →
      ∃ P : Params A B I M F, ∀ x ∈ s, Captures D P x.val := by
  obtain ⟨N,_,_,Q,hQ⟩ := packed D s
  refine ⟨Fintype.card N,?_⟩
  intro M _ _ hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨P,hP⟩ := combine (C := C) D Q (empty A B I Empty F) e.injective
    (f := Empty.elim) (by intro i; cases i) (by intro i j; cases j)
  refine ⟨P,fun x hx => ?_⟩
  obtain ⟨U,hU⟩ := hQ _ hx
  obtain ⟨W,hW⟩ := hP U 0
  exact ⟨W,by rw [hW,observed_zero,add_zero,hU]⟩

end
end Multiplicity.Frames

