import Positioning.Frames.Reduction
import Positioning.Elimination.Bound
import Mathlib.Algebra.Field.ZMod

/-! Every attainable observation over the prime field has an
integral lift in the same dimension. Lift the free generators by
lifting elementary transvections in a factorisation. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M F : Type} [CommRing F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]

variable {p : ℕ} [Fact p.Prime]

def liftEntry (t : ZMod p) : ℤ := t.val

@[simp] theorem lift_entry (t : ZMod p) : Int.castRingHom (ZMod p) (liftEntry t) = t := by
  simp [liftEntry]

theorem lift_base (g : SpecialLinearGroup N (ZMod p)) :
    ∃ G : SpecialLinearGroup N ℤ, SpecialLinearGroup.map (Int.castRingHom (ZMod p)) G = g := by
  obtain ⟨l,hn,hl,rfl⟩ := Elimination.factor (N := N) (F := ZMod p) g
  clear hn
  induction l with
  | nil => exact ⟨1,map_one _⟩
  | cons a l ih =>
    rw [List.forall_mem_cons] at hl
    obtain ⟨b,hb⟩ := ih hl.2
    obtain ⟨i,j,hij,t,rfl⟩ := hl.1
    refine ⟨SpecialLinearGroup.transvection hij (liftEntry t) * b,?_⟩
    rw [map_mul,hb,List.prod_cons]
    congr 1
    apply Subtype.ext
    ext x y
    simp only [sl_map,Elimination.row,SpecialLinearGroup.transvection_coe,Matrix.map_apply,
      Matrix.add_apply,Matrix.single_apply,Matrix.one_apply,map_add]
    split_ifs <;> simp [liftEntry]

omit [Fintype N] [DecidableEq N] in
theorem lift_matrix (X : Matrix C N (ZMod p)) :
    (X.map liftEntry).map (Int.castRingHom (ZMod p)) = X := by
  ext i j; exact lift_entry _

def liftRaw (t : Triple N (ZMod p)) : Triple N ℤ :=
  (liftEntry ∘ t.1,t.2.1.map liftEntry,t.2.2.map liftEntry)

omit [Fintype N] [DecidableEq N] in
theorem lift_raw (t : Triple N (ZMod p)) :
    changeTriple (Int.castRingHom (ZMod p)) (liftRaw t) = t := by
  have he : Int.castRingHom (ZMod p) ∘ (liftEntry ∘ t.1) = t.1 := by ext i; exact lift_entry _
  simp only [changeTriple,liftRaw,lift_matrix,he]

theorem lift_params (P : Params A B I N (ZMod p)) :
    ∃ Q : Params A B I N ℤ, changeParams (Int.castRingHom (ZMod p)) Q = P := by
  choose g hg using fun i => lift_base (P.1.1 i)
  refine ⟨((g,fun a => (P.1.2 a).map liftEntry),fun i => liftRaw (P.2 i)),?_⟩
  simp only [changeParams,changeBase,hg,lift_matrix,lift_raw]

theorem lift_observation (D : Pattern A B I J) (z : space D C (ZMod p)) :
    ∃ x : space D C ℤ, z.val = fun i => (x.val i : ZMod p) := by
  obtain ⟨N,_,_,P,U,h⟩ := (show z.val ∈ attainable D C (ZMod p) from z.property)
  obtain ⟨Q,hQ⟩ := lift_params P
  refine ⟨⟨_,reachable D Q (U.map liftEntry)⟩,?_⟩
  change z.val = Int.castRingHom (ZMod p) ∘ observed D Q (U.map liftEntry)
  rw [← map_observed,lift_matrix,hQ,h]

end
end Multiplicity.Frames

