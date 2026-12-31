import Positioning.Frames.Chart
import Positioning.Frames.Universal

/-!
For each fixed pattern and degree, in every sufficiently large block
dimension the probability of failing the universal test tends to zero
as p tends to infinity.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

open Differences
variable {A B I J C N F W : Type} [Field F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [AddCommMonoid W] {d : ℕ}

omit [DecidableEq N] in
theorem push_degree {U : W → Matrix C N F} (h : Entries d U)
    {v : W → Triple N F} (hv : ∀ i, Degree 1 (fun w => encode (v w) i)) (i : Coord C) :
    Degree (d+1+d) (fun w => encode (push (U w) (v w)) i) := by
  rcases i with c|⟨_|_,c,b⟩
  · have hh (i : N) : Degree 1 (fun w => (v w).1 i) := hv (.inl i)
    change Degree _ (fun w => (U w *ᵥ (v w).1) c)
    simp only [mulVec,dotProduct]
    exact (Degree.sum univ (fun i w => U w c i * (v w).1 i)
      (fun i _ => (h _ _).mul (hh i))).mono (by omega)
  · have hh : Entries 1 (fun w => (v w).2.1) := fun i j => hv (.inr (false,i,j))
    exact ((h.mul hh).mul h.transpose) c b
  · have hh : Entries 1 (fun w => (v w).2.2) := fun i j => hv (.inr (true,i,j))
    exact ((h.mul hh).mul h.transpose) c b

theorem readout_degree (D : Pattern A B I J)
    (hd : ∀ j, Bounded N (D.op j) (baseDegree B N) d)
    (P : Params A B I N F) (U : Matrix C (B × N) F) (z : Readout J C) :
    Degree (d+1+d) (fun w => observed D (move w P) U z) := by
  obtain ⟨j,i⟩ := z
  simp only [observed_eq]
  have hh := (entries_const 0 U).mul (hd j (move_base P))
  rw [zero_add] at hh
  exact push_degree hh (move_input _ _) _

open Layers
variable [Fintype I] [Fintype A] [Fintype J] [Fintype C]

set_option synthInstance.maxSize 1024 in
theorem frequency (D : Pattern A B I J) (C : Type) [Fintype C] (L : ℕ) :
    ∃ r : ℕ, ∀ (N : Type) [Fintype N] [DecidableEq N], r ≤ Fintype.card N →
      ∃ k : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime],
        (𝔼 P : Params A B I N (ZMod p), flag (¬ Universal D C L P)) ≤ failure p k := by
  obtain ⟨r,hr⟩ := universal D C L
  refine ⟨r,?_⟩
  intro N _ _ hn
  obtain ⟨k,hk⟩ := pattern_degree N D (baseDegree B N)
  refine ⟨testDegree (Readout J C) (k+1+k) L,?_⟩
  intro p _
  exact generic (Z := Readout J C) (Ω := Params A B I N (ZMod p))
    (W := Directions A B I N (ZMod p)) (U := Matrix C (B × N) (ZMod p)) (n := k+1+k)
    (d := L) (attainable D C (ZMod p)) (observed D) move move_onto (reachable D)
    (readout_degree D hk) (hr N hn p)

end
end Multiplicity.Frames

