import Positioning.Frames.Expression
import Positioning.Frames.Transfer
import Positioning.Frames.Rank
import Positioning.Frames.Universal

/-!
The group-valued specialization principle used in §§5–7. A relation
stable under simultaneous core rotations survives arbitrary changes
at isolated occurrences and classwise matrix substitutions elsewhere.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M T : Type} [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq T] {p m L : ℕ} [Fact p.Prime]

variable [Fintype J] [Finite T] {D : Pattern A B I J} {P : Params A B I N (ZMod p)}
  {s : Finset T} {u : J → T}

theorem specialize (hb : Even (Fintype.card B)) (R : Room (B × N) p L)
    (hc : 2*L ≤ Fintype.card C) (hL : (m+1)^s.card ≤ L) (hu : ∀ j, u j ∈ s)
    (hp : Universal D C L P) {v : J → Triple (B × N) (ZMod p)} (hv : Variation D P v)
    (w : FreeGroup J) (H : Subgroup (Space m T (B × N) p))
    (h : ∀ g, rotate m T (B × N) p g (eval m u (moved D P) w) ∈ H) :
    eval m u v w ∈ H := by
  let _ : Finite (Module.Dual (ZMod p) (Triple (B × N) (ZMod p))) := dual_finite
  have he := all_matrices R hL (eval_mem hu _ w) H h
  refine compressed R.length hL hc (eval_mem hu _ w) H ?_
  intro U V
  rw [← rebuild_subst]
  refine transfer (T := space D C (ZMod p)) (f := observed D P) R.length (length_le hL)
    (fun x => eval_mem hu _ w) (rebuild_curve u w U) H
    (reachable D P) hp ?_ (readout V v) (hv.attain hb V)
  intro Y
  change eval m u (rebuild U (readout Y (moved D P))) w ∈ H
  rw [rebuild_subst]
  exact he _

theorem specialize_stable (hb : Even (Fintype.card B)) (R : Room (B × N) p L)
    (hc : 2*L ≤ Fintype.card C) (hL : (m+1)^s.card ≤ L) (hu : ∀ j, u j ∈ s)
    (hp : Universal D C L P) {v : J → Triple (B × N) (ZMod p)} (hv : Variation D P v)
    (w : FreeGroup J) (H : Subgroup (Space m T (B × N) p))
    (hs : ∀ g x, x ∈ H → rotate m T (B × N) p g x ∈ H)
    (h : eval m u (moved D P) w ∈ H) :
    eval m u v w ∈ H :=
  specialize hb R hc hL hu hp hv w H (fun g => hs g _ h)

end
end Multiplicity.Frames

