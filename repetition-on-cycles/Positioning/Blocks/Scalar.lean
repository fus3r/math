import Positioning.Blocks.Triangular

/-! A scalar pivot by one column addition, and a sweep down the
remaining rows. Both operations use lower unitriangular matrices. -/
namespace Multiplicity.Blocks
open Finset Words
open Matrix hiding col
open Frames (col col_other col_self shear)
open scoped Matrix Classical commutatorElement
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable [LinearOrder N] {x : Mat N F} {s : Finset N} {i j : N}

def Below (s : Finset N) (x : Mat N F) := ∀ j ∉ s, ∀ i, j < i → x i j = 0

theorem Below.pivot (h : Below s x) (hj : j ∈ s) (hm : ∀ i ∈ s, j ≤ i) (hx : x.det = 1) :
    ∃ r : Mat N F, Uni OrderDual.toDual r ∧ Below s (x*r) ∧ (x*r) j j ≠ 0 := by
  by_cases hn : x j j ≠ 0
  · exact ⟨1,Uni.one _,by simpa,by simpa⟩
  have he := congrArg (fun M : Mat N F => M j j) (x.mul_nonsing_inv (hx.symm ▸ isUnit_one))
  rw [Matrix.mul_apply,Matrix.one_apply_eq] at he
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero (he.trans_ne one_ne_zero)
  have hz := left_ne_zero_of_mul hk
  have hjk : j < k := by
    rcases lt_trichotomy j k with h' | h' | h'
    · exact h'
    · exact (hn (h'.symm ▸ hz)).elim
    exact (hz (h k (fun ht => h'.not_ge (hm _ ht)) _ h')).elim
  refine ⟨_,Uni.row hjk 1,?_,?_⟩
  · intro l hl i hi
    have hlj : l ≠ j := fun ht => hl (ht.symm ▸ hj)
    rw [mul_transvection_apply_of_ne _ _ _ _ hlj,h l hl i hi]
  · rw [mul_transvection_apply_same,not_ne_iff.mp hn,one_mul,zero_add]; exact hz

theorem Below.pass (h : Below s x) (hm : ∀ k ∉ s, k < j)
    (_hi : j < i) (c : F) : Below s (transvection i j c * x) := by
  intro k hk l hl
  by_cases he : l = i
  · rw [he,transvection_mul_apply_same,h k hk _ (hl.trans_le (le_of_eq he)),
      h k hk _ (hm k hk),mul_zero,add_zero]
  rw [transvection_mul_apply_of_ne _ _ _ _ he,h k hk _ hl]

theorem Below.clear (h : Below s x) (hm : ∀ k ∉ s, k < j) (hn : x j j ≠ 0)
    (t : Finset N) :
    ∃ l : Mat N F, Uni OrderDual.toDual l ∧ Below s (l*x) ∧ (l*x) j j = x j j ∧
      ∀ i ∈ t, j < i → (l*x) i j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1,Uni.one _,by simpa,by simp,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨l,hu,hb,he,h0⟩ := ih
    by_cases hji : j < i
    · let c := -(l*x) i j / x j j
      refine ⟨_,(Uni.row hji c).mul hu OrderDual.toDual.injective,?_⟩
      rw [Matrix.mul_assoc]
      refine ⟨hb.pass hm hji c,?_,?_⟩
      · rw [transvection_mul_apply_of_ne _ _ _ _ hji.ne,he]
      intro k hk hkj
      rcases mem_insert.mp hk with rfl | hk
      · rw [transvection_mul_apply_same,he,div_mul_cancel₀ _ hn,add_neg_cancel]
      have hki : k ≠ i := fun e => hi (e ▸ hk)
      rw [transvection_mul_apply_of_ne _ _ _ _ hki,h0 _ hk hkj]
    exact ⟨l,hu,hb,he,fun k hk hkj => h0 k ((mem_insert.mp hk).resolve_left
      (fun e => hji (e ▸ hkj))) hkj⟩

end
end Multiplicity.Blocks

