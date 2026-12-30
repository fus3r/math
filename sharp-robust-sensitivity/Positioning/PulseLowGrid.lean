import Positioning.PulseLowCode

namespace Pulse.Lower
open Strip Finset
noncomputable section

variable {m : ℕ}

def grid (m : ℕ) : Word (m*m) ≃ (Fin m → Word m) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

theorem grid_apply (x : Word (m*m)) (i j : Fin m) :
    grid m x i j = x (finProdFinEquiv (i,j)) := rfl

theorem grid_flip_row (x : Word (m*m)) (j : Fin (m*m)) :
    grid m (Strip.flip j x) (finProdFinEquiv.symm j).1 =
      Strip.flip (finProdFinEquiv.symm j).2 (grid m x (finProdFinEquiv.symm j).1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  funext i
  simp [grid_apply,Strip.flip]

theorem grid_flip_other (x : Word (m*m)) {j : Fin (m*m)} {i : Fin m}
    (h : i ≠ (finProdFinEquiv.symm j).1) : grid m (Strip.flip j x) i = grid m x i := by
  funext k
  rw [grid_apply,grid_apply]
  apply flip_other
  intro he
  exact h (by rw [← he,Equiv.symm_apply_apply])

def alarm (M : Finset (Word m)) (x : Word (m*m)) : Bool :=
  decide (∃ i, grid m x i ∈ M)

@[simp] theorem alarm_true {M : Finset (Word m)} {x : Word (m*m)} :
    alarm M x = true ↔ ∃ i, grid m x i ∈ M := by simp [alarm]

private theorem marked_row {M : Finset (Word m)} {x : Word (m*m)}
    {j : Fin (m*m)} {i : Fin m} (h : grid m x i ∈ M)
    (hj : alarm M (Strip.flip j x) ≠ alarm M x) :
    (finProdFinEquiv.symm j).1 = i := by
  by_contra hn
  apply hj
  rw [alarm_true.mpr (show ∃ i, grid m x i ∈ M from ⟨i,h⟩)]
  exact alarm_true.mpr ⟨i, by rwa [grid_flip_other x (Ne.symm hn)]⟩

private theorem quiet_hit {M : Finset (Word m)} {x : Word (m*m)}
    {j : Fin (m*m)} (h : ¬∃ i, grid m x i ∈ M)
    (hj : alarm M (Strip.flip j x) ≠ alarm M x) :
    Strip.flip (finProdFinEquiv.symm j).2 (grid m x (finProdFinEquiv.symm j).1) ∈ M := by
  have he : alarm M (Strip.flip j x) = true := by
    have hx : alarm M x = false := by simp [alarm,h]
    rw [hx] at hj
    simpa using hj
  obtain ⟨i,hi⟩ := alarm_true.mp he
  by_cases hn : i = (finProdFinEquiv.symm j).1
  · rw [hn,grid_flip_row] at hi
    exact hi
  rw [grid_flip_other x hn] at hi
  exact (h ⟨i,hi⟩).elim

theorem alarm_bound {M : Finset (Word m)} (hM : GoodMarks M)
    (x : Word (m*m)) : sens (alarm M) x ≤ m := by
  let S := univ.filter (fun j => alarm M (Strip.flip j x) ≠ alarm M x)
  change S.card ≤ m
  conv_rhs => rw [← Fintype.card_fin m, ← card_univ]
  by_cases h : ∃ i, grid m x i ∈ M
  · obtain ⟨i,hi⟩ := h
    apply card_le_card_of_injOn (fun j => (finProdFinEquiv.symm j).2) (fun _ _ => mem_univ _)
    intro a ha b hb he
    apply finProdFinEquiv.symm.injective
    exact Prod.ext ((marked_row hi (mem_filter.mp ha).2).trans
      (marked_row hi (mem_filter.mp hb).2).symm) he
  · apply card_le_card_of_injOn (fun j => (finProdFinEquiv.symm j).1) (fun _ _ => mem_univ _)
    intro a ha b hb he
    change (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm b).1 at he
    have h₁ := quiet_hit h (mem_filter.mp ha).2
    have h₂ := quiet_hit h (mem_filter.mp hb).2
    rw [he] at h₁
    exact finProdFinEquiv.symm.injective (Prod.ext he (hM.1 _ _ _ h₁ h₂))

end
end Pulse.Lower
