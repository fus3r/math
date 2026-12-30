import Positioning.PulseLabels

namespace Pulse
open Strip Finset Classical
noncomputable section
variable {n : ℕ}

def height (x : Word n) (w : List (Fin n)) (i : ℕ) :=
  (delta x (endpt x (w.take i))).card

def leftTest (A : ℕ → Word n → Prop) (x : Word n) (h r i : ℕ) (y : Word n) :=
  A i y ∧ (i < h → (delta x y).card < r)

def rightTest (A : ℕ → Word n → Prop) (d i : ℕ) (y : Word n) :=
  A (d-i) y

theorem rev_take {x : Word n} {w : List (Fin n)} (he : endpt x w = x) (t : ℕ) :
    endpt x (w.reverse.take t) = endpt x (w.take (w.length-t)) := by
  rw [List.take_reverse]
  have h := endpt_reverse (endpt x (w.take (w.length-t))) (w.drop (w.length-t))
  rw [← endpt_append x, List.take_append_drop, he] at h
  exact h

theorem rev_prefix {x : Word n} {a b : List (Fin n)} (he : endpt x (a ++ b.reverse) = x)
    {t : ℕ} (ht : t ≤ b.length) :
    endpt x ((a ++ b.reverse).take (a.length+b.length-t)) = endpt x (b.take t) := by
  have h := rev_take he t
  rw [List.reverse_append, List.reverse_reverse, List.take_append_of_le_length ht,
    List.length_append, List.length_reverse] at h
  exact h.symm

theorem wt_split {x : Word n} {a b : List (Fin n)} (f : Word n → Bool)
    (he : endpt x (a ++ b.reverse) = x) :
    wt f x (a ++ b.reverse) = wt f x a * wt f x b := by
  have hs := rev_prefix he (le_refl b.length)
  rw [Nat.add_sub_cancel, List.take_left, List.take_length] at hs
  rw [wt_append, hs, wt_reverse]

theorem cap_take (x : Word n) (r : ℕ) (w : List (Fin n)) :
    cap x r w ↔ ∀ i, i ≤ w.length → height x w i ≤ r :=
  tests_iff_take (fun _ y => (delta x y).card ≤ r) x w

/-- All restrictions imposed on a closed walk factor into restrictions on the two parts. -/
theorem split_tests (A : ℕ → Word n → Prop) {x : Word n} {a b : List (Fin n)}
    (he : endpt x (a ++ b.reverse) = x) (r : ℕ)
    (hr : (delta x (endpt x a)).card = r) :
    (tests A x (a ++ b.reverse) ∧
       earliest (a.length+b.length) (height x (a ++ b.reverse)) a.length) ↔
    (cap x r a ∧ tests (leftTest A x a.length r) x a) ∧
      (cap x r b ∧ tests (rightTest A (a.length+b.length)) x b) := by
  simp only [tests_iff_take, cap_take, List.length_append, List.length_reverse,
    earliest, Nat.le_add_right, true_and, height, List.take_left, hr, leftTest, rightTest]
  constructor
  · rintro ⟨h₁,h₂⟩
    have H (i : ℕ) (hi : i ≤ a.length) := And.intro
      (h₁ i (by omega)) (h₂ i (by omega))
    have K (i : ℕ) (hi : i ≤ b.length) := And.intro
      (h₁ (a.length+b.length-i) (by omega)) (h₂ (a.length+b.length-i) (by omega))
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro i hi
      simpa only [List.take_append_of_le_length hi] using (H i hi).2.1
    · intro i hi
      simpa only [List.take_append_of_le_length hi] using And.intro (H i hi).1 (H i hi).2.2
    · intro i hi
      simpa only [rev_prefix he hi] using (K i hi).2.1
    · intro i hi
      simpa only [rev_prefix he hi] using (K i hi).1
  · rintro ⟨⟨ha,ha'⟩,⟨hb,hb'⟩⟩
    have h (i : ℕ) (hi : i ≤ a.length + b.length) :
        A i (endpt x ((a ++ b.reverse).take i)) ∧
        (delta x (endpt x ((a ++ b.reverse).take i))).card ≤ r ∧
        (i < a.length → (delta x (endpt x ((a ++ b.reverse).take i))).card < r) := by
      by_cases hj : i ≤ a.length
      · rw [List.take_append_of_le_length hj]
        exact ⟨(ha' i hj).1,ha i hj,(ha' i hj).2⟩
      · have hk : a.length+b.length-i ≤ b.length := by omega
        have h₁ := hb' _ hk
        have h₂ := rev_prefix he hk
        rw [Nat.sub_sub_self hi] at h₁ h₂
        rw [h₂]
        exact ⟨h₁,hb _ hk,fun hl => by omega⟩
    exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩

end
end Pulse
