import Positioning.Blocks.Scalar
import Positioning.Blocks.Diagonal

/-! No permutation is needed when column and row additions are both
available. Elimination gives two lower unitriangular factors around
one upper triangular matrix. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable [LinearOrder N] {x : Mat N F} {s : Finset N} {i j : N}

theorem Below.finish (h : Below s x) (hs : ∀ j ∈ s, ∀ k ∉ s, k < j) (hx : x.det = 1) :
    ∃ l r : Mat N F, Uni OrderDual.toDual l ∧ Uni OrderDual.toDual r ∧
      (l*x*r).IsUpperTriangular := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · let j := s.min' hn
      have hj := s.min'_mem hn
      have hm : ∀ i ∈ s, j ≤ i := fun i hi => s.min'_le i hi
      obtain ⟨r,hr,hb,hjj⟩ := h.pivot hj hm hx
      obtain ⟨l,hl,hb',_,h0⟩ := hb.clear (hs j hj) hjj univ
      have hh : Below (s.erase j) (l*(x*r)) := by
        intro k hk i hi
        by_cases hkj : k = j
        · subst k
          exact h0 i (mem_univ _) hi
        exact hb' _ (fun ht => hk (mem_erase.mpr ⟨hkj,ht⟩)) i hi
      have ht : ∀ i ∈ s.erase j, ∀ k ∉ s.erase j, k < i := by
        intro i hi k hk
        obtain ⟨hij,hi'⟩ := mem_erase.mp hi
        by_cases hkj : k = j
        · rw [hkj]; exact lt_of_le_of_ne (hm _ hi') hij.symm
        exact hs _ hi' _ (fun hz => hk (mem_erase.mpr ⟨hkj,hz⟩))
      have he : (l*(x*r)).det = 1 := by
        rw [det_mul,det_mul,hl.lower_det,hr.lower_det,hx,one_mul,one_mul]
      obtain ⟨a,b,ha,hb,hf⟩ := ih _ (erase_ssubset hj) hh ht he
      refine ⟨_,_,ha.mul hl OrderDual.toDual.injective,hr.mul hb OrderDual.toDual.injective,?_⟩
      simpa only [Matrix.mul_assoc] using hf
    refine ⟨1,1,Uni.one _,Uni.one _,?_⟩
    rw [Matrix.one_mul,Matrix.mul_one]
    exact fun i k hi => h k (fun ht => hn ⟨_,ht⟩) i hi

theorem upper_split (hu : x.IsUpperTriangular) (hx : x.det = 1) :
    ∃ (r : N → F) (u : Mat N F), (∏ i, r i) = 1 ∧ Uni id u ∧ x = diagonal r * u := by
  let r := fun i => x i i
  have he : (∏ i, r i) = 1 := (det_of_isUpperTriangular hu).symm.trans hx
  have hn := prod_ne_zero_iff.mp (he.trans_ne one_ne_zero)
  let a := fun i => (r i)⁻¹
  refine ⟨r,diagonal a * x,he,⟨?_,?_⟩,?_⟩
  · intro i j h
    rw [diagonal_mul,hu h,mul_zero]
  · intro i
    rw [diagonal_mul]
    exact inv_mul_cancel₀ (hn i (mem_univ _))
  · have hh : (fun i => r i * a i) = fun _ => 1 :=
      funext fun i => mul_inv_cancel₀ (hn i (mem_univ _))
    rw [← Matrix.mul_assoc,diagonal_mul_diagonal,hh,diagonal_one,Matrix.one_mul]

end
end Multiplicity.Blocks

