import Positioning.PulsePeak

namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

theorem wt_wal_preserved (f : Word n → Bool) (x : Word n) (w : List (Fin n))
    (S : Finset (Fin n)) (hw : ∀ i ∈ w, i ∈ S) :
    val (f x) * wal S x * wt f x w =
      val (f (endpt x w)) * wal S (endpt x w) * wt f x w := by
  induction w generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [endpt, wt]
    by_cases h : f (Strip.flip i x) = f x
    · simp [edge, h]
    · have h₁ : val (f x) * wal S x =
          val (f (Strip.flip i x)) * wal S (Strip.flip i x) := by
        rw [wal_flip (hw i (by simp)), val_ne h, neg_mul_neg]
      rw [h₁, mul_left_comm, ih _ (fun j hj => hw j (by simp [hj])), mul_left_comm]

theorem walks_swap {U : Finset (Fin n)} {a b : List (Fin n)} (h : a ++ b ∈ walks U) :
    b ++ a ∈ walks U := by
  simpa only [mem_walks, twofold, List.length_append, List.toFinset_append,
    List.count_append, add_comm b.length a.length, union_comm b.toFinset a.toFinset,
    add_comm (List.count _ b) (List.count _ a)] using h

def reroot (q : ℕ) (z : Word n × List (Fin n)) : Word n × List (Fin n) :=
  (endpt z.1 (z.2.take q), z.2.drop q ++ z.2.take q)

theorem reroot_left (x : Word n) (a b : List (Fin n)) :
    reroot a.length (x,a ++ b) = (endpt x a,b ++ a) := by simp [reroot]

theorem reroot_mem (U : Finset (Fin n)) (q : ℕ) (z : Word n × List (Fin n))
    (hz : z ∈ univ ×ˢ walks U) : reroot q z ∈ univ ×ˢ walks U :=
  mem_product.mpr ⟨mem_univ _, walks_swap (by rw [List.take_append_drop]
                                              exact (mem_product.mp hz).2)⟩

theorem reroot_inv {U : Finset (Fin n)} {q t : ℕ} (ht : q + t = 2 * U.card)
    (z : Word n × List (Fin n)) (hz : z ∈ univ ×ˢ walks U) :
    reroot t (reroot q z) = z := by
  rcases z with ⟨x,w⟩
  have hw : w ∈ walks U := (mem_product.mp hz).2
  have hlen := (mem_walks.mp hw).1
  have h : t = (w.drop q).length := by simp [hlen]; omega
  rw [h, show reroot q (x,w) = (endpt x (w.take q),w.drop q ++ w.take q) from rfl,
    reroot_left, ← endpt_append, List.take_append_drop, endpt_walk x hw]

theorem rotate_pair (f : Word n → Bool) (U S : Finset (Fin n)) (h : U ⊆ S)
    (x : Word n) (a b : List (Fin n)) (hw : a ++ b ∈ walks U) :
    val (f x) * wal S x * wt f x (a ++ b) =
      val (f (endpt x a)) * wal S (endpt x a) * wt f (endpt x a) (b ++ a) := by
  have he : endpt (endpt x a) b = x := endpt_append x a b ▸ endpt_walk x hw
  have hs : ∀ i ∈ a, i ∈ S := by
    intro i hi
    apply h
    rw [← (mem_walks.mp hw).2.1]
    simp [hi]
  rw [wt_append, wt_append, he, ← mul_assoc, wt_wal_preserved _ _ _ _ hs]
  ring

open Classical in
def rooted (f : Word n → Bool) (U : Finset (Fin n)) (x : Word n) : ℝ :=
  ∑ q ∈ range (2 * U.card + 1), ∑ w ∈ walks U,
    if tests (maxTest (sens f) x (2 * U.card) q) x w then wt f x w else 0

open Classical in
theorem reroot_one (f : Word n → Bool) (U S : Finset (Fin n)) (h : U ⊆ S)
    (q : ℕ) (hq : q ≤ 2 * U.card) :
    (∑ z ∈ (univ : Finset (Word n)) ×ˢ walks U, val (f z.1) * wal S z.1 *
      (if earliest (2 * U.card) (fun i => sens f (endpt z.1 (z.2.take i))) q then
        wt f z.1 z.2 else 0)) =
    ∑ z ∈ (univ : Finset (Word n)) ×ˢ walks U, val (f z.1) * wal S z.1 *
      (if tests (maxTest (sens f) z.1 (2 * U.card) q) z.1 z.2 then wt f z.1 z.2 else 0) := by
  refine sum_bij' (fun z _ => reroot q z) (fun z _ => reroot (2 * U.card - q) z)
    (reroot_mem U _) (reroot_mem U _) (reroot_inv (by omega)) (reroot_inv (by omega)) ?_
  rintro ⟨x,w⟩ hz
  have hw : w ∈ walks U := (mem_product.mp hz).2
  have hlen := (mem_walks.mp hw).1
  have aux (a b : List (Fin n)) (h₁ : q = a.length) (h₂ : w = a ++ b) :
      val (f x) * wal S x *
          (if earliest (2 * U.card) (fun i => sens f (endpt x (w.take i))) q then wt f x w else 0)
      = val (f (endpt x a)) * wal S (endpt x a) *
          (if tests (maxTest (sens f) (endpt x a) (2 * U.card) q) (endpt x a) (b ++ a)
           then wt f (endpt x a) (b ++ a) else 0) := by
    subst w q
    have he := endpt_walk x hw
    rw [endpt_append] at he
    rw [← hlen, List.length_append, earliest_rotate _ _ _ _ he]
    split
    · exact rotate_pair f U S h x a b hw
    · simp
  exact aux (w.take q) (w.drop q) (by simp [Nat.min_eq_left (show q ≤ w.length by omega)])
    (List.take_append_drop q w).symm

theorem rooted_eq (f : Word n → Bool) (U : Finset (Fin n))
    (S : Finset (Fin n)) (h : U ⊆ S) :
    (∑ x, val (f x) * wal S x * rooted f U x) =
    ∑ x, val (f x) * wal S x * walkSum f U x := by
  classical
  have hh := sum_congr (s₁ := range (2 * U.card + 1)) rfl
    (fun q hq => reroot_one f U S h q (Nat.le_of_lt_succ (mem_range.mp hq)))
  rw [sum_comm, sum_comm (s := range (2 * U.card + 1)), sum_product, sum_product] at hh
  simp only [← mul_sum, earliest_sum] at hh
  unfold rooted walkSum
  rw [hh]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]

end
end Pulse
