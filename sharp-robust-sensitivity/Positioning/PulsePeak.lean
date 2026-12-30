import Positioning.PulseHalf
import Positioning.PulseWal

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

/-- The first time attaining a maximum, including both endpoints. -/
def earliest (d : ℕ) (g : ℕ → ℕ) (q : ℕ) : Prop :=
  q ≤ d ∧ ∀ t, t ≤ d → g t ≤ g q ∧ (t < q → g t < g q)

theorem earliest_ex (d : ℕ) (g : ℕ → ℕ) : ∃! q, earliest d g q := by
  obtain ⟨j, hj, hj'⟩ := exists_max_image (range (d+1)) g ⟨0, by simp⟩
  let T := (range (d+1)).filter (fun i => g i = g j)
  have he : T.Nonempty := ⟨j, by simp [T, hj]⟩
  let q := T.min' he
  obtain ⟨hq, hq'⟩ := mem_filter.mp (min'_mem _ he)
  change q ∈ range (d+1) at hq
  change g q = g j at hq'
  have h : earliest d g q := by
    refine ⟨Nat.le_of_lt_succ (mem_range.mp hq), ?_⟩
    intro t ht
    have hm : t ∈ range (d+1) := mem_range.mpr (by omega)
    rw [hq']
    exact ⟨hj' t hm, fun hl => lt_of_le_of_ne (hj' t hm) (fun e =>
      (Nat.not_le.mpr hl) (min'_le _ t (mem_filter.mpr ⟨hm,e⟩)))⟩
  refine ⟨q,h,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := h.2 t ht.1
  obtain ⟨h₃,h₄⟩ := ht.2 q h.1
  omega

open Classical in
theorem earliest_sum (d : ℕ) (g : ℕ → ℕ) (c : ℝ) :
    (∑ q ∈ range (d+1), if earliest d g q then c else 0) = c := by
  obtain ⟨q,hq,hu⟩ := earliest_ex d g
  rw [sum_eq_single_of_mem q (mem_range.mpr (Nat.lt_succ_iff.mpr hq.1)), ite_eq_left hq]
  intro t _ ht
  exact ite_eq_right (fun h => ht (hu t h))

theorem tests_iff_take (A : ℕ → Word n → Prop) (x : Word n) (w : List (Fin n)) :
    tests A x w ↔ ∀ i, i ≤ w.length → A i (endpt x (w.take i)) := by
  constructor
  · intro h i hi
    simpa [List.length_take, Nat.min_eq_left hi] using h _ (List.take_prefix i w)
  · rintro h l ⟨s,rfl⟩
    simpa using h l.length (by simp)

theorem take_shift (x : Word n) (a b : List (Fin n)) (i : ℕ) (hi : a.length ≤ i) :
    endpt x ((a ++ b).take i) = endpt (endpt x a) (b.take (i - a.length)) := by
  rw [List.take_append, List.take_of_length_le hi, endpt_append]

def maxTest (g : Word n → ℕ) (x : Word n) (d q i : ℕ) (y : Word n) : Prop :=
  g y ≤ g x ∧ (d ≤ i + q → i < d → g y < g x)

/-- A maximum at the junction becomes a collection of pointwise tests after rotation. -/
theorem earliest_rotate (g : Word n → ℕ) (x : Word n) (a b : List (Fin n))
    (h : endpt (endpt x a) b = x) :
    earliest (a.length + b.length) (fun i => g (endpt x ((a ++ b).take i))) a.length ↔
      tests (maxTest g (endpt x a) (a.length + b.length) a.length)
        (endpt x a) (b ++ a) := by
  simp only [earliest, Nat.le_add_right, true_and, List.take_left,
    tests_iff_take, List.length_append, maxTest]
  constructor
  · intro H i hi
    by_cases h' : i < b.length
    · have h₁ := H (a.length + i) (by omega)
      rw [take_shift _ _ _ _ (by omega), Nat.add_sub_cancel_left] at h₁
      rw [List.take_append_of_le_length (Nat.le_of_lt h')]
      exact ⟨h₁.1,fun e => by omega⟩
    · have h₁ := H (i - b.length) (by omega)
      rw [List.take_append_of_le_length (by omega)] at h₁
      rw [take_shift _ _ _ _ (by omega), h]
      exact ⟨h₁.1, fun _ e => h₁.2 (by omega)⟩
  · intro H i hi
    by_cases h' : i < a.length
    · have h₁ := H (b.length + i) (by omega)
      rw [take_shift _ _ _ _ (by omega), Nat.add_sub_cancel_left, h] at h₁
      rw [List.take_append_of_le_length (Nat.le_of_lt h')]
      exact ⟨h₁.1, fun _ => h₁.2 (by omega) (by omega)⟩
    · have h₁ := H (i - a.length) (by omega)
      rw [List.take_append_of_le_length (by omega)] at h₁
      rw [take_shift _ _ _ _ (by omega)]
      exact ⟨h₁.1, fun e => by omega⟩

end
end Pulse
