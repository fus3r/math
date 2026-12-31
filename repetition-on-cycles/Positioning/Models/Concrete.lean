import Positioning.Models.Stage
import Positioning.Words.Size
import Positioning.Frames.Independent

/-!
The finite assumptions of the type argument hold in the word groups
on any choice of labels. The number of available ambient labels does
not enter the rank or class bound.
-/
namespace Multiplicity.Models
open Layers Words Frames Subgroup Finset SemidirectProduct
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {N A B I J T C E : Type} [Fintype N] [DecidableEq N] [DecidableEq T]
  [Finite T] [Fintype I] {p m L : ℕ} [Fact p.Prime]

abbrev Total (m : ℕ) (T N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] :=
  Space m T N p ⋊[rotate m T N p] CoreGroup N (ZMod p)

abbrev root (m : ℕ) (T N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] :
    CoreGroup N (ZMod p) →* Total m T N p := inr

abbrev embed (m : ℕ) (T N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] :
    Space m T N p →* Total m T N p := inl

def privatePart (m : ℕ) (N : Type) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N]
    (label : I → T) : Subgroup (Total m T N p) :=
  (letters m (univ.image label) N p).map (embed m T N p)

variable [Fintype (Total m T N p)] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem concrete (label : I → T) (π : Rep (Total m T N p) E)
    (R : Room N p L) (hL : (m+1)^Fintype.card I ≤ L) :
    Stage p L (Fintype.card N) (Nat.card (Tests I N L))
      (root m T N p) (privatePart m N p label) π := by
  let s := univ.image label
  let H := letters m s N p
  have hh : (m+1)^s.card ≤ L := (Nat.pow_le_pow_right (by omega) card_image_le).trans hL
  let _ : Finite (Space m T N p) := Finite.of_injective (embed m T N p) inl_injective
  let _ := Fintype.ofFinite (Space m T N p)
  refine ⟨Fact.out,?_,Elimination.generated _ _ _,normalizes (fun g _ h => rotate_mem g h),
    short_map ((length_le hh).short R.length) _,?_,?_,?_⟩
  · intro k hk
    obtain ⟨x,_,he⟩ := hk
    exact (congrArg SemidirectProduct.right he.symm)
  · rw [privatePart,← Nat.card_congr (H.equivMapOfInjective (embed m T N p) inl_injective).toEquiv]
    exact Words.size label hL
  · rintro _ ⟨x,hx,rfl⟩
    rw [differences_inl]
    exact mem_map_of_mem _ (orbit_differences R hh hx _
      (fun g => Subgroup.subset_closure (Set.mem_range_self g)))
  · rintro _ ⟨x,hx,rfl⟩ v
    have he := orbit_operator (π.comp (embed m T N p)) R hh hx v
    have hh' : rotations (root m T N p) (embed m T N p x) =
        (orbitSpan x).map (embed m T N p) := rotates_inl _
    rw [hh',proj_map π inl_injective]
    simp only [root,embed,conjugate_inl]
    exact he

end
end Multiplicity.Models

