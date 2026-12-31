import Positioning.Frames.ActDegree
import Positioning.Elimination.Degree

/-! Independent polynomial translations of the base matrices,
the two ring generators and the raw input entries. -/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

open Differences
variable {A B I J C N F W : Type} [Field F] [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [AddCommMonoid W] {d : ℕ}

abbrev Directions (A B I N F : Type) [Field F] [Fintype B] [Fintype N] :=
  ((A → Elimination.Domain (B × N) F) × (Bool → Mat N F)) × (I → Triple (B × N) F)

def move (w : Directions A B I N F) : Equiv.Perm (Params A B I N F) :=
  ((Equiv.mulLeft (fun a => Elimination.chart (w.1.1 a))).prodCongr
    (Equiv.addLeft w.1.2)).prodCongr (Equiv.addLeft w.2)

theorem move_def (w : Directions A B I N F) (P : Params A B I N F) :
    move w P = ((fun a => Elimination.chart (w.1.1 a) * P.1.1 a,w.1.2 + P.1.2),w.2 + P.2) :=
  rfl

theorem move_onto (P Q : Params A B I N F) : ∃ w, move w P = Q := by
  choose v hv using fun a => Elimination.chart_surjective (Q.1.1 a * (P.1.1 a)⁻¹)
  refine ⟨((v,Q.1.2-P.1.2),Q.2-P.2),?_⟩
  simp only [move_def,hv,sub_add_cancel,inv_mul_cancel_right]

def baseDegree (B N : Type) [Fintype B] [Fintype N] :=
  Elimination.degree (Fintype.card (B × N)) + 1

theorem move_base (P : Params A B I N F) :
    Polynomial (baseDegree B N) (fun w => (move w P).1) := by
  constructor
  · intro a i j
    have hh := Elimination.chart_right (P.1.1 a) i j
    exact (hh.comp (fun w : Directions A B I N F => w.1.1 a)
      (fun _ _ => rfl)).mono (Nat.le_succ _)
  · intro b i j
    have hh := linear (fun w : Directions A B I N F => w.1.2 b i j) (fun _ _ => rfl)
    exact (hh.add (constant _ (P.1.2 b i j))).mono (Nat.le_add_left _ _)

omit [Fintype N] [DecidableEq N] in
theorem triple_degree {v : W → Triple N F} (a : Triple N F)
    (h : ∀ x y, v (x+y) = v x + v y) (i : Coord N) :
    Degree 1 (fun w => encode (v w + a) i) := by
  simp only [encode_add,Pi.add_apply]
  apply Degree.add _ (constant _ _)
  exact linear _ (fun x y => by rw [h,encode_add]; rfl)

theorem move_input (P : Params A B I N F) (i : I) (z : Coord (B × N)) :
    Degree 1 (fun w => encode ((move w P).2 i) z) :=
  triple_degree (v := fun w : Directions A B I N F => w.2 i) (P.2 i) (fun _ _ => rfl) z

end
end Multiplicity.Frames

