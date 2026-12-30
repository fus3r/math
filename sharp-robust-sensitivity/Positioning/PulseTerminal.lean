import Positioning.PulseMark

/-! Terminal state and length determine all the required multiplicities. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem mem_delta_endpt {x : Word n} {w : List (Fin n)} {i : Fin n} :
    i ∈ delta x (endpt x w) ↔ w.count i % 2 ≠ 0 := by
  simp only [delta, mem_filter, mem_univ, true_and, endpt_parity]
  split <;> simp [*]

theorem counts_delta {R I : Finset (Fin n)} {w : List (Fin n)}
    (x : Word n) (hc : counts R I w) : delta x (endpt x w) = R := by
  ext i
  rw [mem_delta_endpt, hc i]
  by_cases hr : i ∈ R <;> by_cases hi : i ∈ I <;> simp [hr, hi]

theorem disjoint_seen (R : Finset (Fin n)) (w : List (Fin n)) :
    Disjoint R (seen R w) := by
  exact disjoint_left.mpr fun _ hr hl => (mem_seen.mp hl).2 hr

theorem counts_of_terminal {R I : Finset (Fin n)} {w : List (Fin n)}
    (x : Word n) (he : delta x (endpt x w) = R) (hs : seen R w = I)
    (hl : w.length = R.card + 2 * I.card) : counts R I w := by
  have hd : Disjoint R I := by rw [← hs]; exact disjoint_seen _ _
  let b (i : Fin n) : ℕ := (if i ∈ R then 1 else 0) + (if i ∈ I then 2 else 0)
  have lower (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) : b i ≤ w.count i := by
    have hr : i ∈ R ↔ w.count i % 2 ≠ 0 := by rw [← he, mem_delta_endpt]
    by_cases h : i ∈ R
    · simp only [b, ite_eq_left h, ite_eq_right (disjoint_left.mp hd h), Nat.add_zero]
      have := hr.mp h
      omega
    · by_cases hi : i ∈ I
      · have hm : 0 < w.count i := by
          rw [← hs] at hi
          exact List.count_pos_iff.mpr (mem_seen.mp hi).1
        simp only [b, ite_eq_right h, ite_eq_left hi, Nat.zero_add]
        have hz : w.count i % 2 = 0 := not_ne_iff.mp (mt hr.mpr h)
        omega
      · simp [b,h,hi]
  have sum_b : ∑ i, b i = w.length := by
    simp only [b, sum_add_distrib, ← sum_filter]
    simp [hl, Nat.mul_comm]
  intro i
  have heq : w.count i = b i := by
    by_contra hn
    have lt := lt_of_le_of_ne (lower i (mem_univ i)) (Ne.symm hn)
    have hlt := Finset.sum_lt_sum lower ⟨i,mem_univ i,lt⟩
    rw [sum_b, count_total] at hlt
    exact (lt_irrefl _ hlt)
  rw [heq]
  by_cases h : i ∈ R
  · simp [b,h,disjoint_left.mp hd h]
  · simp [b,h]

def goalV (x : Word n) (R : Finset (Fin n)) : Word n :=
  fun i => if i ∈ R then !(x i) else x i

theorem eq_goalV {x y : Word n} {R : Finset (Fin n)} :
    y = goalV x R ↔ delta x y = R := by
  constructor
  · rintro rfl
    ext i
    by_cases h : i ∈ R <;> simp [delta,goalV,h]
  · intro h
    funext i
    have hi : x i ≠ y i ↔ i ∈ R := by rw [← h]; simp [delta]
    simp only [goalV, ← hi]
    cases x i <;> cases y i <;> simp

end
end Pulse
