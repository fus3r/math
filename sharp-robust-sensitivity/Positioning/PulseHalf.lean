import Positioning.PulseWalk

/-! Half walks have one crossing of every direction in R and two uses of every
direction in I. The three symbols specify their order of use. -/
namespace Pulse
open Strip Finset
noncomputable section

variable {n : ℕ}

inductive Step
  | cross | birth | ret
  deriving DecidableEq

def mark (R L : Finset (Fin n)) : List (Fin n) → List Step
  | [] => []
  | i :: l =>
    if i ∈ R then Step.cross :: mark R L l
    else if i ∈ L then Step.ret :: mark R L l
    else Step.birth :: mark R (insert i L) l

def counts (R I : Finset (Fin n)) (w : List (Fin n)) : Prop :=
  ∀ i, w.count i = if i ∈ R then 1 else if i ∈ I then 2 else 0

def delta (x y : Word n) : Finset (Fin n) :=
  univ.filter (fun i => x i ≠ y i)

def cap (x : Word n) (r : ℕ) (w : List (Fin n)) : Prop :=
  ∀ l, l <+: w → (delta x (endpt x l)).card ≤ r

def tests (A : ℕ → Word n → Prop) (x : Word n) (w : List (Fin n)) : Prop :=
  ∀ l, l <+: w → A l.length (endpt x l)

open Classical in
def halves (A : ℕ → Word n → Prop) (x : Word n) (R I : Finset (Fin n))
    (p : List Step) : Finset (List (Fin n)) :=
  (words n p.length).filter fun w =>
    Disjoint R I ∧ counts R I w ∧ mark R ∅ w = p ∧ cap x R.card w ∧ tests A x w

def amp (f : Word n → Bool) (A : ℕ → Word n → Prop) (x : Word n) (R I : Finset (Fin n))
    (p : List Step) : ℝ :=
  ∑ w ∈ halves A x R I p, wt f x w

def layer (n r : ℕ) : Finset (Finset (Fin n)) := univ.powersetCard r

@[simp] theorem mem_layer {R : Finset (Fin n)} {r : ℕ} : R ∈ layer n r ↔ R.card = r := by
  simp [layer]

@[simp] theorem mark_length (R L : Finset (Fin n)) (w : List (Fin n)) :
    (mark R L w).length = w.length := by
  induction w generalizing L with
  | nil => rfl
  | cons i w ih => simp only [mark]; split_ifs <;> simp [ih]

@[simp] theorem mem_halves {A : ℕ → Word n → Prop} {x : Word n} {R I : Finset (Fin n)}
    {p : List Step} {w : List (Fin n)} :
    w ∈ halves A x R I p ↔
      Disjoint R I ∧ counts R I w ∧ mark R ∅ w = p ∧ cap x R.card w ∧ tests A x w := by
  simp only [halves, mem_filter, mem_words]
  exact ⟨And.right, fun h => ⟨by rw [← h.2.2.1, mark_length], h⟩⟩

end
end Pulse
