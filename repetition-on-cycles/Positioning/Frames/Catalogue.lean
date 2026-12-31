import Positioning.Frames.Specialize

/-!
One finite catalogue covers all applications at a given path length.
Occurrences may repeat an entry in the catalogue. Pull back the
degree-one family of words along the coordinate selection before
applying the universal test.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M T : Type} [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq T] {p m L : ℕ} [Fact p.Prime]

variable {X : Type} [Fintype X] [Fintype J] [Finite T]
  {D : Pattern A B I J} {P : Params A B I N (ZMod p)} {s : Finset T} {u : J → T}

def restrict (E : Pattern A B I X) (r : J → X) : Pattern A B I J :=
  ⟨E.label ∘ r,E.op ∘ r⟩

def pull (r : J → X) (z : Readout X C → ZMod p) : Readout J C → ZMod p :=
  fun ji => z (r ji.1,ji.2)

omit [Fintype X] [Fintype J] [Fintype C] [Fact p.Prime] in
theorem pull_surj (E : Pattern A B I X) (r : J → X) {z : Readout J C → ZMod p}
    (h : z ∈ space (restrict E r) C (ZMod p)) :
    ∃ y ∈ space E C (ZMod p), pull r y = z := by
  obtain ⟨M,_,_,Q,V,rfl⟩ := (show z ∈ attainable (restrict E r) C (ZMod p) from h)
  exact ⟨_,reachable E Q V,rfl⟩

omit [Fintype X] [Fintype J] [Finite T] [Fintype N] [DecidableEq N] in
theorem pull_curve (r : J → X) (u : J → T) (w : FreeGroup J) (U : Matrix N C (ZMod p)) :
    Curve 1 0 (fun x => eval m u (rebuild U (pull r x)) w) := by
  intro l hl
  have hh : Differences.Degree (1*l.length)
      (fun x => (eval m u (rebuild U x) w).coeff l) := rebuild_curve u w U l hl
  exact hh.comp (pull r) (fun _ _ => rfl)

theorem subpattern {E : Pattern A B I X} (r : J → X) (hb : Even (Fintype.card B))
    (R : Room (B × N) p L) (hc : 2*L ≤ Fintype.card C)
    (hL : (m+1)^s.card ≤ L) (hu : ∀ j, u j ∈ s)
    (hp : Universal E C L P) {v : J → Triple (B × N) (ZMod p)}
    (hv : Variation (restrict E r) P v)
    (w : FreeGroup J) (H : Subgroup (Space m T (B × N) p))
    (h : ∀ g, rotate m T (B × N) p g (eval m u (moved (restrict E r) P) w) ∈ H) :
    eval m u v w ∈ H := by
  let _ : Finite (Module.Dual (ZMod p) (Triple (B × N) (ZMod p))) := dual_finite
  have he := all_matrices R hL (eval_mem hu _ w) H h
  refine compressed R.length hL hc (eval_mem hu _ w) H ?_
  intro U V
  obtain ⟨y,hy,hy'⟩ := pull_surj E r (hv.attain hb V)
  change pull r y = readout V v at hy'
  rw [← rebuild_subst,← hy']
  refine transfer (T := space E C (ZMod p)) (f := observed E P) R.length (length_le hL)
    (fun x => eval_mem hu _ w) (pull_curve r u w U) H (reachable E P) hp ?_ y hy
  intro Y
  change eval m u (rebuild U (readout Y (moved (restrict E r) P))) w ∈ H
  rw [rebuild_subst]
  exact he _

def catalogue (I : Type) (S : Finset (Op A B)) : Pattern A B I (I × S) :=
  ⟨Prod.fst,fun i => i.2.val⟩

def Rule (m : ℕ) (S : Finset (Op A B)) (P : Params A B I N (ZMod p)) :=
  ∀ {J T : Type} [Fintype J] [DecidableEq T] [Finite T] (D : Pattern A B I J),
    (∀ j, D.op j ∈ S) → ∀ (label : I → T) (v : J → Triple (B × N) (ZMod p)),
    Variation D P v → ∀ (w : FreeGroup J) (H : Subgroup (Space m T (B × N) p)),
      (∀ g, rotate m T (B × N) p g (eval m (label ∘ D.label) (moved D P) w) ∈ H) →
      eval m (label ∘ D.label) v w ∈ H

theorem rule [Fintype I] {S : Finset (Op A B)} (hb : Even (Fintype.card B))
    (R : Room (B × N) p L) (hc : 2*L ≤ Fintype.card C) (hL : (m+1)^Fintype.card I ≤ L)
    (hp : Universal (catalogue I S) C L P) : Rule m S P := by
  intro J T _ _ _ D h label v hv w H hh
  let r : J → I × S := fun j => (D.label j,⟨D.op j,h j⟩)
  have hc' : (univ.image label).card ≤ Fintype.card I := card_image_le
  exact subpattern (E := catalogue I S) r hb R hc
    ((Nat.pow_le_pow_right (by omega) hc').trans hL)
    (u := label ∘ D.label) (fun _ => mem_image_of_mem _ (mem_univ _)) hp hv w H hh

end
end Multiplicity.Frames

