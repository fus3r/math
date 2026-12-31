import Positioning.Elimination.Steps

/-! Produce a unit pivot with at most two row additions, retaining
all the columns already processed. The final pivot is one by the
determinant identity. -/
namespace Multiplicity.Elimination
open Matrix
open scoped Classical
noncomputable section

variable {N F : Type*} [DecidableEq N] [Fintype N] [Field F]

variable {A : SL N F} {s : Finset N} {j : N}

theorem Done.last (h : Done {j} A) : A.val j j = 1 := by
  let c := fun k => A.val k j
  have he : (1 : Matrix N N F).updateCol j (fun k => ∑ i, c i • (1 : Matrix N N F) k i) =
      A.val := by
    ext a b
    by_cases hb : b = j
    · simp [hb,Matrix.one_apply,c]
    · rw [updateCol_ne hb,h b (by simpa using hb)]
  have ht := det_updateCol_sum (1 : Matrix N N F) j c
  rw [he,A.property,det_one,smul_eq_mul,mul_one] at ht
  exact ht.symm

theorem Done.set_one (h : Done s A) {t : N} (ht : t ∈ s)
    (htj : j ≠ t) (hn : A.val t j ≠ 0) :
    ∃ B, Reach 1 A B ∧ Done s B ∧ B.val j j = 1 := by
  let c := (1 - A.val j j) / A.val t j
  refine ⟨_,Reach.row A htj c,h.row ht htj _,?_⟩
  rw [row_same,show c * A.val t j = 1 - A.val j j from div_mul_cancel₀ _ hn,
    add_sub_cancel]

theorem Done.normalize (h : Done s A) (hj : j ∈ s) :
    ∃ B, Reach 2 A B ∧ Done s B ∧ B.val j j = 1 := by
  by_cases hu : ∃ t ∈ s, t ≠ j
  · obtain ⟨t,ht,htj⟩ := hu
    by_cases hu : ∃ k ∈ s, j ≠ k ∧ A.val k j ≠ 0
    · obtain ⟨k,hk,hjk,hne⟩ := hu
      obtain ⟨B,hB,hb,he⟩ := h.set_one hk hjk hne
      exact ⟨B,hB.mono (by decide),hb,he⟩
    obtain ⟨i,hi,hne⟩ := h.pivot hj
    have hij : i = j := by by_contra ht; exact hu ⟨i,hi,Ne.symm ht,hne⟩
    subst i
    have hz : A.val t j = 0 := by by_contra h'; exact hu ⟨t,ht,Ne.symm htj,h'⟩
    have hn : (Elimination.row htj 1 * A).val t j ≠ 0 := by rwa [row_same,hz,zero_add,one_mul]
    obtain ⟨B,hB,hb,he⟩ := (h.row hj htj 1).set_one ht (Ne.symm htj) hn
    exact ⟨B,(Reach.row _ _ _).trans hB,hb,he⟩
  · have hs : s = {j} := by
      ext k
      exact ⟨fun hk => Finset.mem_singleton.mpr (by by_contra hn; exact hu ⟨k,hk,hn⟩),
        fun hk => (Finset.mem_singleton.mp hk).symm ▸ hj⟩
    subst s
    exact ⟨A,.refl _ _,h,h.last⟩

theorem Done.clear (h : Done s A) (hj : j ∈ s) (ha : A.val j j = 1) (t : Finset N) :
    ∃ B, Reach t.card A B ∧ Done s B ∧ B.val j j = 1 ∧
      ∀ i ∈ t, i ≠ j → B.val i j = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨A,.refl _ _,h,ha,by simp⟩
  | @insert i t hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    obtain ⟨B,hB,hb,he,ht⟩ := ih
    by_cases hij : i = j
    · refine ⟨B,hB.mono (by omega),hb,he,?_⟩
      intro k hk hk'
      exact ht _ ((Finset.mem_insert.mp hk).resolve_left (hij ▸ hk')) hk'
    let c := -B.val i j
    refine ⟨_,hB.trans (.row _ hij c),hb.row hj hij _,?_,?_⟩
    · rw [row_other _ _ _ _ _ (Ne.symm hij),he]
    intro k hk hkj
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [row_same,he,mul_one]; exact add_neg_cancel _
    · have hki : k ≠ i := fun e => hi (e ▸ hk)
      rw [row_other _ _ _ _ _ hki,ht k hk hkj]

end
end Multiplicity.Elimination
