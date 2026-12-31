import Positioning.Blocks.Column

/-! Clear a block column, keeping a single unnormalised block at the
very last step. -/
namespace Multiplicity.Blocks
open Finset Words Matrix
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

theorem Done.normalize (h : Done s g) (hc : Cheap f d) (hj : j ∈ s)
    (hi : i ∈ s) (hij : i ≠ j) (hu : IsUnit (block g j j)) :
    ∃ a : Big B N F, f g ≤ f a + 2*d ∧ Done s a ∧ block a j j = 1 := by
  let u := (1 - block g i j) * (block g j j)⁻¹
  let b := shear hij u * g
  have he : block b i j = 1 := by
    unfold b u
    rw [same,Matrix.mul_assoc,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one,add_sub_cancel]
  let w := 1 - block b j j
  refine ⟨_,?_,(h.row hj hij u).row hi (Ne.symm hij) w,?_⟩
  · have hb := hc.row g hij u
    change f g ≤ f b + d at hb
    change f g ≤ f (shear (Ne.symm hij) w * b) + 2*d
    linarith [hc.row b (Ne.symm hij) w]
  · change block (shear (Ne.symm hij) w * b) j j = _
    rw [same,he,Matrix.mul_one]
    exact add_sub_cancel _ _

theorem Done.clear (h : Done s g) (hc : Cheap f d) (hd : 0 ≤ d)
    (hj : j ∈ s) (hu : IsUnit (block g j j)) (t : Finset B) :
    ∃ a : Big B N F, f g ≤ f a + t.card * d ∧ Done s a ∧ block a j j = block g j j ∧
      ∀ i ∈ t, i ≠ j → block a i j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨g,by simp,h,rfl,by simp⟩
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
    obtain ⟨a,ha,ha',he,h0⟩ := ih
    by_cases hij : i = j
    · refine ⟨a,by linarith,ha',he,?_⟩
      intro k hk hk'
      exact h0 _ ((mem_insert.mp hk).resolve_left (hij ▸ hk')) hk'
    let u := -block a i j * (block g j j)⁻¹
    refine ⟨_,?_,ha'.row hj hij u,?_,?_⟩
    · linarith [hc.row a hij u]
    · rw [other _ _ _ _ _ (Ne.symm hij),he]
    intro k hk hkj
    rcases mem_insert.mp hk with rfl | hk
    · rw [same,he]
      unfold u
      rw [Matrix.mul_assoc,nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu),
        Matrix.mul_one,add_neg_cancel]
    · have hki : k ≠ i := fun e => hi (e ▸ hk)
      rw [other _ _ _ _ _ hki,h0 k hk hkj]

theorem Done.reduce [Fintype F] (h : Done s g) (hc : Cheap f d) (hd : 0 ≤ d)
    (hj : j ∈ s) (hi : i ∈ s) (hij : i ≠ j) :
    ∃ a : Big B N F, f g ≤ f a + (2*Fintype.card B + 2)*d ∧ Done (s.erase j) a := by
  obtain ⟨a,ha,ha',hu⟩ := h.unit hc hj
  obtain ⟨b,hb,hb',he⟩ := ha'.normalize hc hj hi hij hu
  obtain ⟨c,hh,hc',he',h0⟩ := hb'.clear hc hd hj (he.symm ▸ isUnit_one) univ
  rw [card_univ] at hh
  refine ⟨c,?_,?_⟩
  · have ht : ((s.erase j).card : ℝ) ≤ Fintype.card B := by exact_mod_cast card_le_univ _
    linarith [mul_le_mul_of_nonneg_right ht hd]
  intro k hk l
  by_cases hkj : k = j
  · subst k
    by_cases hlj : l = j
    · rw [hlj,he',he,ite_eq_left rfl]
    rw [h0 l (mem_univ _) hlj,ite_eq_right hlj]
  exact hc' _ (fun h => hk (mem_erase.mpr ⟨hkj,h⟩)) _

end
end Multiplicity.Blocks

