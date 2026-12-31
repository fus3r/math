import Positioning.Words.Substitution
import Positioning.Words.Triple
import Positioning.Differences.Vector

/-! Polynomial substitutions on the concrete letter space. Only
genuine letters are used to prove the degree bounds. -/
namespace Multiplicity.Words
open List
open scoped Classical
noncomputable section

variable {F I D : Type*} [Field F] {m : ℕ} {w : Text I D}
open Module
variable {V U T : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup T] [Module F T]
open Differences
variable {W N : Type*} [AddCommMonoid W] [DecidableEq I] {d : ℕ}

theorem atom_curve (i : I) {u : W → V} (h : Differences.Coordinates F d u) :
    Curve d 0 (fun x => atom (F := F) m i (u x)) := by
  intro z _
  by_cases hz : Allowed m z
  · have hh (a : I × Dual F V) : Degree d (fun x => put i (coordinates F (u x)) a) := by
      by_cases ha : a.1 = i
      · simp only [put,ite_eq_left ha]; exact h _
      · simp only [put,ite_eq_right ha]; exact constant _ _
    unfold Order
    simp only [atom,letter_coeff _ hz,rawExp,tensor,div_eq_mul_inv]
    exact (Degree.prod z (fun a x => put i (coordinates F (u x)) a)
      (fun a _ => hh a)).scale_right _
  · exact Order.zero fun _ => Record.zero _ _ hz

theorem substitution_curve {s : Finset I} {x : ArrayGroup m I V F} (hx : x ∈ generated m s V F)
    {P : W → V →ₗ[F] U} (h : ∀ v, Differences.Coordinates F d (fun t => P t v)) :
    Curve d 0 (fun t => applyLinear (P t) m I x) := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,v,rfl⟩ := hx
    simp only [apply_atom]
    exact atom_curve _ (h _)
  | one => simp only [map_one]; exact Curve.one
  | mul _ _ _ _ h₁ h₂ =>
    simp only [map_mul]
    exact h₁.mul h₂
  | inv _ _ h => simp only [map_inv]; exact h.inv

variable [Fintype N] [DecidableEq N]

theorem triple_degree {P : W → Mat N F} (h : Entries d P) (v : Triple N F) :
    Differences.Coordinates F (d+d) (fun t => tripleMap (P t) v) := by
  apply Differences.Coordinates.prod
  · exact vector _ fun i => (h.mulVec _ i).mono (by omega)
  apply Differences.Coordinates.prod
  · exact ((h.mul (entries_const 0 _)).mul h.transpose).coordinates
  · exact ((h.mul (entries_const 0 _)).mul h.transpose).coordinates

theorem triple_curve {s : Finset I} {x : ArrayGroup m I (Triple N F) F}
    (hx : x ∈ generated m s (Triple N F) F) {P : W → Mat N F} (h : Entries d P) :
    Curve (d+d) 0 (fun t => applyLinear (tripleMap (P t)) m I x) :=
  substitution_curve hx (triple_degree h)

end
end Multiplicity.Words
