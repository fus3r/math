import Positioning.PulseWalk
import Positioning.PulseWal
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem count_words_step (g : List (Fin n) → ℝ) (k : ℕ) :
    (∑ w ∈ words n (k+1), g w) =
    ∑ i : Fin n, ∑ w ∈ words n k, g (i :: w) := by
  rw [words, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hj
    exact h (List.cons.inj (hu.trans hv.symm)).1

theorem count_words_allowed (U : Finset (Fin n)) (k : ℕ) :
    (∑ w ∈ words n k, if w.toFinset ⊆ U then (1:ℝ) else 0) = (U.card:ℝ)^k := by
  induction k with
  | zero => rw [words, Finset.sum_singleton]; simp
  | succ k ih =>
    rw [count_words_step]
    have h (i : Fin n) : (∑ w ∈ words n k, if (i :: w).toFinset ⊆ U then (1:ℝ) else 0)
          = if i ∈ U then (U.card:ℝ)^k else 0 := by
      by_cases hi : i ∈ U
      · simpa [List.toFinset_cons, Finset.insert_subset_iff, hi] using ih
      · simp [List.toFinset_cons, Finset.insert_subset_iff, hi]
    simp_rw [h]
    rw [← Finset.sum_filter, show univ.filter (fun i => i ∈ U) = U by ext; simp]
    simp [pow_succ, mul_comm]

private theorem count_cons_exact {U : Finset (Fin n)} {k : ℕ} (h : U.card = k+1)
    (i : Fin n) (w : List (Fin n)) (hl : w.length = k) :
    (i :: w).toFinset = U ↔ i ∈ U ∧ w.toFinset = U.erase i := by
  rw [List.toFinset_cons]
  constructor
  · intro he
    have hi : i ∉ w.toFinset := by
      intro hi
      rw [Finset.insert_eq_of_mem hi] at he
      have hh := w.toFinset_card_le
      rw [he, h, hl] at hh
      omega
    rw [← he]
    simp [hi]
  · rintro ⟨hi, hw⟩
    rw [hw, Finset.insert_erase hi]

theorem count_words_exact (k : ℕ) (U : Finset (Fin n)) (h : U.card = k) :
    (∑ w ∈ words n k, if w.toFinset = U then (1:ℝ) else 0) = (k.factorial:ℝ) := by
  induction k generalizing U with
  | zero => simp [words, Finset.card_eq_zero.mp h]
  | succ k ih =>
    rw [count_words_step]
    have e (i : Fin n) :
        (∑ w ∈ words n k, if (i :: w).toFinset = U then (1:ℝ) else 0) =
        if i ∈ U then (k.factorial:ℝ) else 0 := by
      by_cases hi : i ∈ U
      · simp only [hi, ite_true]
        rw [← ih (U.erase i) (by rw [Finset.card_erase_of_mem hi, h]; omega)]
        refine Finset.sum_congr rfl fun w hw => ?_
        simp only [count_cons_exact h i w (mem_words.mp hw)]
        simp [hi]
      · simp only [hi, ite_false]
        refine Finset.sum_eq_zero fun w hw => ?_
        simp only [count_cons_exact h i w (mem_words.mp hw)]
        simp [hi]
    simp_rw [e]
    rw [← Finset.sum_filter, show univ.filter (fun i => i ∈ U) = U by ext; simp]
    simp [h, Nat.factorial_succ]

theorem closed_twofold {w : List (Fin n)} {x : Word n} (hd : endpt x w = x)
    (hl : w.length = 2 * w.toFinset.card) :
    ∀ i ∈ w.toFinset, w.count i = 2 := by
  have hh (i : Fin n) (hi : i ∈ w.toFinset) : 2 ≤ w.count i := by
    have hp := List.count_pos_iff.mpr (List.mem_toFinset.mp hi)
    have he := congrFun hd i
    rw [endpt_parity] at he
    split_ifs at he with h
    · omega
    · simp at he
  have hs : ∑ i ∈ w.toFinset, w.count i = w.length := by
    simp
  intro i hi
  by_contra hn
  have he : ∑ _i ∈ w.toFinset, 2 < ∑ i ∈ w.toFinset, w.count i :=
    Finset.sum_lt_sum hh ⟨i, hi, lt_of_le_of_ne (hh i hi) (Ne.symm hn)⟩
  rw [hs, hl, Finset.sum_const, smul_eq_mul, Nat.mul_comm] at he
  exact lt_irrefl _ he

theorem pulse_mobius (a b : Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (h : ∀ V ⊆ S, (∑ U ∈ V.powerset, a U) = ∑ U ∈ V.powerset, b U)
    (V : Finset (Fin n)) (hv : V ⊆ S) : a V = b V := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    have hvv : V ∈ V.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    have hs := h V hv
    rw [← Finset.sum_erase_add _ _ hvv, ← Finset.sum_erase_add _ b hvv] at hs
    have ht : ∑ U ∈ V.powerset.erase V, a U = ∑ U ∈ V.powerset.erase V, b U := by
      refine Finset.sum_congr rfl fun U hu => ?_
      obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hu
      have huv := Finset.mem_powerset.mp hu
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨huv, hne⟩) (huv.trans hv)
    rw [ht] at hs
    exact add_left_cancel hs

theorem pulse_sum_exact (V : Finset (Fin n)) (k : ℕ) (f : List (Fin n) → ℝ) :
    (∑ U ∈ V.powerset, ∑ w ∈ words n k, if w.toFinset = U then f w else 0) =
    ∑ w ∈ words n k, if w.toFinset ⊆ V then f w else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [Finset.sum_ite_eq, Finset.mem_powerset]

end
end Pulse

