import Positioning.PulseHalf

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def seen (R : Finset (Fin n)) (w : List (Fin n)) : Finset (Fin n) :=
  w.toFinset \ R

@[simp] theorem mem_seen {R : Finset (Fin n)} {w : List (Fin n)} {i : Fin n} :
    i ∈ seen R w ↔ i ∈ w ∧ i ∉ R := by simp [seen]

@[simp] theorem seen_nil (R : Finset (Fin n)) : seen R [] = ∅ := by simp [seen]

theorem seen_cons (R : Finset (Fin n)) (i : Fin n) (w : List (Fin n)) :
    seen R (i :: w) = if i ∈ R then seen R w else insert i (seen R w) := by
  ext j
  by_cases h : j = i
  · subst j
    by_cases h : i ∈ R <;> simp [h]
  · split <;> simp [h]

theorem seen_snoc (R : Finset (Fin n)) (w : List (Fin n)) (i : Fin n) :
    seen R (w ++ [i]) = if i ∈ R then seen R w else insert i (seen R w) := by
  rw [← seen_cons]
  ext j
  simp [or_comm]

theorem mark_append (R L : Finset (Fin n)) (w v : List (Fin n)) :
    mark R L (w ++ v) = mark R L w ++ mark R (L ∪ seen R w) v := by
  induction w generalizing L with
  | nil => simp [mark]
  | cons i w ih =>
    by_cases hr : i ∈ R
    · simp [mark, hr, seen_cons, ih]
    by_cases hl : i ∈ L
    · have he : L ∪ insert i (seen R w) = L ∪ seen R w := by
        ext j
        by_cases h : j = i
        · subst j; simp [hl]
        · simp [h]
      simp [mark, hr, hl, seen_cons, ih, he]
    have he : L ∪ insert i (seen R w) = insert i L ∪ seen R w := by
      ext j; simp
    simp [mark, hr, hl, seen_cons, ih, he]

def sym (R L : Finset (Fin n)) (i : Fin n) : Step :=
  if i ∈ R then .cross else if i ∈ L then .ret else .birth

theorem mark_snoc (R : Finset (Fin n)) (w : List (Fin n)) (i : Fin n) :
    mark R ∅ (w ++ [i]) = mark R ∅ w ++ [sym R (seen R w) i] := by
  rw [mark_append, empty_union]
  unfold sym
  split_ifs <;> simp [mark, *]

theorem mark_birth (R : Finset (Fin n)) (w : List (Fin n)) :
    (mark R ∅ w).count .birth = (seen R w).card := by
  induction w using List.reverseRecOn with
  | nil => simp [mark]
  | append_singleton w i ih =>
    rw [mark_snoc, List.count_append, ih, seen_snoc]
    by_cases hr : i ∈ R
    · simp [sym, hr]
    by_cases hl : i ∈ seen R w
    · rw [ite_eq_right hr, insert_eq_of_mem hl]
      simp [sym, hr, hl]
    · rw [ite_eq_right hr, card_insert_of_notMem hl]
      simp [sym, hr, hl]

theorem mark_cross (R L : Finset (Fin n)) (w : List (Fin n)) :
    (mark R L w).count .cross = ∑ i ∈ R, w.count i := by
  induction w generalizing L with
  | nil => simp [mark]
  | cons i w ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, sum_ite_eq]
    by_cases hr : i ∈ R
    · simp [mark, hr, ih]
    by_cases hl : i ∈ L <;> simp [mark, hr, hl, ih]

theorem step_total (p : List Step) :
    p.count .cross + p.count .birth + p.count .ret = p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp <;> omega

theorem count_total (w : List (Fin n)) :
    ∑ i, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, sum_ite_eq, mem_univ,
      ite_true, ih, List.length_cons]

theorem counts_seen {R I : Finset (Fin n)} {w : List (Fin n)}
    (hd : Disjoint R I) (hc : counts R I w) : seen R w = I := by
  ext i
  by_cases hi : i ∈ R
  · have hn := disjoint_left.mp hd hi
    simp [hi, hn]
  · by_cases hi' : i ∈ I <;> simp [← List.count_pos_iff, hc i, hi, hi']

theorem counts_length {R I : Finset (Fin n)} {w : List (Fin n)}
    (hd : Disjoint R I) (hc : counts R I w) : w.length = R.card + 2 * I.card := by
  have he (i : Fin n) :
      w.count i = (if i ∈ R then 1 else 0) + (if i ∈ I then 2 else 0) := by
    by_cases hi : i ∈ R
    · simp [hc i, hi, disjoint_left.mp hd hi]
    · simp [hc i, hi]
  rw [← count_total]
  simp only [he, sum_add_distrib, ← sum_filter]
  simp [Nat.mul_comm]

theorem mark_counts {R I : Finset (Fin n)} {w : List (Fin n)}
    (hd : Disjoint R I) (hc : counts R I w) :
    (mark R ∅ w).count .cross = R.card ∧ (mark R ∅ w).count .birth = I.card ∧
    (mark R ∅ w).count .ret = I.card := by
  have cross : (mark R ∅ w).count .cross = R.card := by
    rw [mark_cross, sum_const_nat (fun i hi => (hc i).trans (ite_eq_left hi)), Nat.mul_one]
  have birth : (mark R ∅ w).count .birth = I.card := by
    rw [mark_birth, counts_seen hd hc]
  have h := step_total (mark R ∅ w)
  rw [mark_length, counts_length hd hc] at h
  exact ⟨cross,birth,by omega⟩

end
end Pulse
