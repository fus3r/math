import Positioning.Frames.FiniteAction
import Positioning.Frames.Tensor
import Positioning.Frames.Space

/-!
Each label and projected free word gives a separate summand of the
observation space. The finite permutation factor selects the word.
Zero input on the other labels selects the label.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

def key (D : Pattern A B I J) (j : J) := (D.label j,proj (D.op j))

def select (D : Pattern A B I J) (k : I × FreeGroup A) (z : Readout J C → F) :
    Readout J C → F := fun ji => if key D ji.1 = k then z ji else 0

omit [Fintype N] [DecidableEq N] in
theorem encode_zero (i : Coord N) : encode (0 : Triple N F) i = 0 := map_zero (extract F i)

variable [Fintype J] (hb : Even (Fintype.card B))

include hb in
theorem select_mem (D : Pattern A B I J) {z : Readout J C → F} (hz : z ∈ space D C F) (t : J) :
    select D (key D t) z ∈ space D C F := by
  obtain ⟨N,_,_,P,U,rfl⟩ := (show z ∈ attainable D C F from hz)
  obtain ⟨Y,_,ρ,d,hd⟩ := distinguish (fun i => proj (D.op i))
  let y (i) := ρ (proj (D.op i)) d
  let E (v : Y) := inc F (copies B (along N v))
  let Q : Params A B I (N × Y) F :=
    (tensorBase hb P.1 ρ,fun i => if i = D.label t then push (E d) (P.2 i) else 0)
  let V := U * (E (y t))ᵀ
  refine (show select D (key D t) (observed D P U) = observed D Q V from ?_) ▸
    (show observed D Q V ∈ space D C F from reachable D Q V)
  funext ⟨j,i⟩
  simp only [select,key,Prod.mk.injEq,observed,moved,Q]
  by_cases hj : D.label j = D.label t
  · rw [ite_eq_left hj]
    have hact : (act (tensorBase hb P.1 ρ) (D.op j)).val * E d =
        E (y j) * (act P.1 (D.op j)).val := tensor_word hb P.1 ρ _ _
    rw [push_mul (act _ _).val,hact,← push_mul (E (y j)),push_mul V]
    by_cases he : proj (D.op j) = proj (D.op t)
    · have hself : V * E (y j) = U := by
        have hy : y j = y t := by simp only [y,he]
        rw [hy]
        unfold V E
        rw [Matrix.mul_assoc,inc_self (copies_inj
          (show Function.Injective (along N (y t)) from fun _ _ h => congrArg Prod.fst h)),
          Matrix.mul_one]
      rw [hself,ite_eq_left ⟨hj,he⟩]
    · have hn : y t ≠ y j := fun h => he (hd _ _ h.symm)
      have hd' (a b : B × N) :
          copies B (along N (y t)) a ≠ copies B (along N (y j)) b :=
        fun h => hn (congrArg (fun x => x.2.2) h)
      have hzero : V * E (y j) = 0 := by
        unfold V E
        rw [Matrix.mul_assoc,inc_disjoint hd',Matrix.mul_zero]
      rw [hzero,push_zero,encode_zero,ite_eq_right (fun h => he h.2)]
  · simp only [hj,false_and,ite_false,map_zero,encode_zero]

end
end Multiplicity.Frames

