import Positioning.PulseBase

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

def endpt (x : Word n) : List (Fin n) → Word n
  | [] => x
  | i :: l => endpt (flip i x) l

def wt (f : Word n → Bool) (x : Word n) : List (Fin n) → ℝ
  | [] => 1
  | i :: l => edge f i x * wt f (flip i x) l

def traceV (x : Word n) : List (Fin n) → List (Word n)
  | [] => [x]
  | i :: l => x :: traceV (flip i x) l

def words (n : ℕ) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | k+1 => univ.biUnion fun i => (words n k).image (List.cons i)

@[simp] theorem mem_words {w : List (Fin n)} {k : ℕ} : w ∈ words n k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [words]
  | succ k ih => cases w <;> simp [words, ih]

def twofold (U : Finset (Fin n)) (w : List (Fin n)) : Prop :=
  w.toFinset = U ∧ ∀ i ∈ U, w.count i = 2

open Classical in
def walks (U : Finset (Fin n)) : Finset (List (Fin n)) :=
  (words n (2 * U.card)).filter (twofold U)

@[simp] theorem mem_walks {w : List (Fin n)} {U : Finset (Fin n)} :
    w ∈ walks U ↔ w.length = 2 * U.card ∧ twofold U w := by
  simp [walks]

def walkSum (f : Word n → Bool) (U : Finset (Fin n)) (x : Word n) : ℝ :=
  ∑ w ∈ walks U, wt f x w

@[simp] theorem endpt_append (x : Word n) (w v : List (Fin n)) :
    endpt x (w ++ v) = endpt (endpt x w) v := by
  induction w generalizing x <;> simp_all [endpt]

theorem wt_append (f : Word n → Bool) (x : Word n) (w v : List (Fin n)) :
    wt f x (w ++ v) = wt f x w * wt f (endpt x w) v := by
  induction w generalizing x <;> simp_all [wt, endpt, mul_assoc]

@[simp] theorem endpt_reverse (x : Word n) (w : List (Fin n)) :
    endpt (endpt x w) w.reverse = x := by
  induction w generalizing x <;> simp_all [endpt]

theorem wt_reverse (f : Word n → Bool) (x : Word n) (w : List (Fin n)) :
    wt f (endpt x w) w.reverse = wt f x w := by
  induction w generalizing x <;> simp_all [endpt, wt_append, wt, edge_flip, mul_comm]

@[simp] theorem traceV_length (x : Word n) (w : List (Fin n)) :
    (traceV x w).length = w.length + 1 := by
  induction w generalizing x <;> simp_all [traceV]

theorem endpt_parity (x : Word n) (w : List (Fin n)) (i : Fin n) :
    endpt x w i = if w.count i % 2 = 0 then x i else !(x i) := by
  induction w generalizing x with
  | nil => simp [endpt]
  | cons j w ih =>
    by_cases h : j = i
    · subst j
      rw [endpt, ih, flip_same, List.count_cons_self]
      split_ifs <;> first | omega | simp
    · simp [endpt, ih, flip_other (Ne.symm h), List.count_cons_of_ne h]

theorem endpt_walk {w : List (Fin n)} {U : Finset (Fin n)} (x : Word n) (h : w ∈ walks U) :
    endpt x w = x := by
  obtain ⟨_, hs, ht⟩ := mem_walks.mp h
  funext i
  rw [endpt_parity]
  by_cases hi : i ∈ U
  · simp [ht i hi]
  · have hm : i ∉ w := by simpa [← hs] using hi
    simp [List.count_eq_zero_of_not_mem hm]

end
end Pulse
