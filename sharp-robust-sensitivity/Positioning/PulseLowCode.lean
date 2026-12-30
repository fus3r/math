import Positioning.PulseBlocks

/-! A parity class and a modular subset sum give a large set of block marks
with at most one marked neighbor at every input. -/
namespace Pulse.Lower
open Strip Finset
noncomputable section

variable {m : ℕ}

private def tag (i : Fin m) : Fin (2*m+1) := ⟨i.val + 1,by omega⟩

private theorem tag_inj : Function.Injective (tag (m:=m)) := by
  intro i j h
  have he := congrArg Fin.val h
  change i.val + 1 = j.val + 1 at he
  exact Fin.ext (Nat.add_right_cancel he)

private theorem tag_sum_ne (i j : Fin m) : tag i + tag j ≠ 0 := by
  intro h
  have he := congrArg Fin.val h
  rw [Fin.val_add,Nat.mod_eq_of_lt] at he
  · change i.val + 1 + (j.val + 1) = 0 at he
    omega
  · change i.val + 1 + (j.val + 1) < 2*m+1
    omega

private def checkSum (x : Word m) : Fin (2*m+1) :=
  ∑ i : Fin m, if x i then tag i else 0

private theorem checkSum_zero (x : Word m) (i : Fin m) (hi : x i = false) :
    checkSum (Strip.flip i x) = checkSum x + tag i := by
  have hs : (∑ j ∈ univ.erase i, if Strip.flip i x j then tag j else 0)
      = ∑ j ∈ univ.erase i, if x j then tag j else 0 := by
    refine sum_congr rfl fun j hj => ?_
    rw [flip_other (mem_erase.mp hj).1]
  unfold checkSum
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ (fun j => if x j then tag j else 0)
    (mem_univ i),hs]
  simp [hi,add_comm]

private theorem checkSum_one (x : Word m) (i : Fin m) (hi : x i = true) :
    checkSum (Strip.flip i x) + tag i = checkSum x := by
  simpa using (checkSum_zero (Strip.flip i x) i (by simp [hi])).symm

private theorem checkSum_opposite (x : Word m) (i j : Fin m)
    (hi : x i = false) (hj : x j = true) :
    checkSum (Strip.flip i x) ≠ checkSum (Strip.flip j x) := by
  intro h
  have he := checkSum_one x j hj
  rw [← h,checkSum_zero x i hi,add_assoc] at he
  exact tag_sum_ne i j (add_left_cancel (he.trans (add_zero _).symm))

private theorem checkSum_inj (x : Word m) :
    Function.Injective (fun i : Fin m => checkSum (Strip.flip i x)) := by
  intro i j h
  change checkSum (Strip.flip i x) = checkSum (Strip.flip j x) at h
  cases hi : x i <;> cases hj : x j
  · rw [checkSum_zero x i hi,checkSum_zero x j hj] at h
    exact tag_inj (add_left_cancel h)
  · exact (checkSum_opposite x i j hi hj h).elim
  · exact (checkSum_opposite x j i hj hi h.symm).elim
  · have he := (checkSum_one x i hi).trans (checkSum_one x j hj).symm
    rw [h] at he
    exact tag_inj (add_left_cancel he)

private def parity (x : Word m) : Bool := decide (wal univ x = -1)

private theorem parity_val (x : Word m) : wal univ x = val (parity x) := by
  have he := wal_sq univ x
  have h : (wal univ x + 1) * (wal univ x - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h with h|h
  · have hh : wal univ x = -1 := by linarith
    simp [parity,hh,val]
  · have hh : wal univ x = 1 := by linarith
    norm_num [parity,hh,val]

def GoodMarks (M : Finset (Word m)) : Prop :=
  (∀ x i j, Strip.flip i x ∈ M → Strip.flip j x ∈ M → i = j) ∧
  (∃ b : Bool, ∀ x ∈ M, wal univ x = val b)

theorem marks_exist (m : ℕ) (hm : 0 < m) :
    ∃ M : Finset (Word m), GoodMarks M ∧ 2^m ≤ 6*m*M.card := by
  let code (x : Word m) := (parity x,checkSum x)
  let fiber (z : Bool × Fin (2*m+1)) := univ.filter (fun x => code x = z)
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun z => (fiber z).card) univ_nonempty
  have hp (x) (hx : x ∈ fiber z) : code x = z := (mem_filter.mp hx).2
  refine ⟨fiber z,⟨?_,z.1,?_⟩,?_⟩
  · intro x i j hi hj
    exact checkSum_inj x (congrArg Prod.snd ((hp _ hi).trans (hp _ hj).symm))
  · intro x hx
    rw [parity_val,← hp x hx]
  · have ht : Set.MapsTo code (↑(univ : Finset (Word m))) ↑(univ : Finset (Bool × Fin (2*m+1))) :=
      fun _ _ => mem_univ _
    calc
      _ = ∑ b, (fiber b).card := by simpa [fiber] using card_eq_sum_card_fiberwise ht
      _ ≤ ∑ _b : Bool × Fin (2*m+1), (fiber z).card := sum_le_sum hz
      _ ≤ _ := by
        simp only [sum_const,card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)

end
end Pulse.Lower
