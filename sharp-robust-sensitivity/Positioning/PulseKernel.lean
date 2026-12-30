import Positioning.PulseTrace
import Positioning.PulseCount

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem pulse_kernel (f : Word n → Bool) (V : Finset (Fin n)) (k : ℕ)
    (x y : Word n) :
    (moveM V (edge f) ^ k) x y =
      ∑ w ∈ words n k, if w.toFinset ⊆ V then
        (if endpt x w = y then wt f x w else 0) else 0 := by
  induction k generalizing x y with
  | zero => rw [pow_zero, Matrix.one_apply, words, Finset.sum_singleton]; by_cases h : x = y <;> simp [endpt, wt, h]
  | succ k ih =>
    rw [pow_succ', moveM_mul, count_words_step]
    have hset : V = univ.filter (fun i => i ∈ V) := by ext; simp
    conv_lhs => arg 1; rw [hset]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ V
    · simp [hi, ih, Finset.mul_sum, Finset.insert_subset_iff, endpt, wt, mul_ite]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : endpt (Strip.flip i x) w = y <;> simp [h]
    · simp [hi, Finset.insert_subset_iff]

def exactWalk (f : Word n → Bool) (k : ℕ) (x : Word n) (U : Finset (Fin n)) : ℝ :=
  ∑ w ∈ words n (2*k), if w.toFinset = U then
    (if endpt x w = x then wt f x w else 0) else 0

def exactCount (k : ℕ) (U : Finset (Fin n)) : ℝ :=
  ∑ w ∈ words n k, if w.toFinset = U then 1 else 0

theorem pulse_exact_sum (f : Word n → Bool) (k : ℕ)
    {V S : Finset (Fin n)} (h : V ⊆ S) :
    (∑ U ∈ V.powerset, ∑ x, val (f x) * wal S x * exactWalk f k x U) =
      ∑ U ∈ V.powerset, exactCount k U * (∑ x, val (f x) * wal S x) := by
  rw [← Finset.sum_mul, show (∑ U ∈ V.powerset, exactCount k U) = (V.card:ℝ)^k from
    (pulse_sum_exact V k (fun _ => 1)).trans (count_words_allowed V k), ← trace_pulse f h k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum, pulse_kernel]
  congr 1
  exact pulse_sum_exact V (2*k) (fun w => if endpt x w = x then wt f x w else 0)

theorem pulse_exact_walk (f : Word n → Bool) (U : Finset (Fin n)) (x : Word n) :
    exactWalk f U.card x U = walkSum f U x := by
  classical
  unfold exactWalk walkSum walks
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w hw => ?_
  by_cases h : twofold U w
  · have he := endpt_walk x (mem_walks.mpr ⟨mem_words.mp hw,h⟩)
    simp [h, h.1, he]
  · have he : w.toFinset = U → endpt x w ≠ x := by
      intro hu hh
      apply h
      exact ⟨hu, by rw [← hu]; exact closed_twofold hh (by rw [hu]; exact mem_words.mp hw)⟩
    by_cases hu : w.toFinset = U
    · simp [hu, he hu, h]
    · simp [hu, h]

theorem walk_identity (f : Word n → Bool) {U S : Finset (Fin n)} (h : U ⊆ S) :
    (∑ x, val (f x) * wal S x * walkSum f U x) =
      (U.card.factorial:ℝ) * (∑ x, val (f x) * wal S x) := by
  have he := pulse_mobius
    (fun V => ∑ x, val (f x) * wal S x * exactWalk f U.card x V)
    (fun V => exactCount U.card V * (∑ x, val (f x) * wal S x))
    S (fun _ hv => pulse_exact_sum f U.card hv) U h
  simp only [pulse_exact_walk, exactCount, count_words_exact U.card U rfl] at he
  exact he

end
end Pulse

