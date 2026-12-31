import Positioning.Ultra.Quiet

/-! Prefixes, full private products and one-coordinate replacements
commute with specialization to the finite groups. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}

theorem push_join (p : ∀ i, Path (G i) k) :
    join (fun j => push fun i => p i j) = push fun i => join (p i) := by
  induction k with
  | zero => exact (map_one push).symm
  | succ k ih =>
    rw [join,ih (fun i j => p i j.succ),push_mul]
    rfl

theorem push_before (p : ∀ i, Path (G i) k) (t : Fin k) :
    before (fun j => push fun i => p i j) t = push fun i => before (p i) t := by
  induction k with
  | zero => exact t.elim0
  | succ k ih =>
    cases t using Fin.cases with
    | zero => simp only [before_zero]; exact (map_one push).symm
    | succ t =>
      simp only [before_succ]
      rw [ih (fun i j => p i j.succ),push_mul]

theorem push_edit (p : ∀ i, Path (G i) k) (t : Fin k) (v : ∀ i, G i) :
    Function.update (fun j => push fun i => p i j) t (push v) =
      fun j => push (fun i => Function.update (p i) t (v i) j) := by
  funext j
  by_cases h : j = t
  · subst j; simp
  simp only [Function.update_of_ne h]

theorem push_sub_eq {D : ∀ i, Subgroup (G i)} {a b : ∀ i, D i}
    (h : push (fun i => (a i : G i)) = push (fun i => (b i : G i))) :
    ∀ᶠ i in along, a i = b i := (push_eq.mp h).mono fun _ e => Subtype.ext e

namespace Fibres
variable {W : Bundle G B J L} (V : Fibres W)

theorem full (p : Path (B × J) k) :
    V.limitCore.full p = fun t => push (fun i => (V.core i).full p t) := by
  funext t
  simp only [Core.full,Core.apply,Core.shifts,before_subgroup]
  change moved (before (fun j => push fun i => ((V.core i).shift (p j) : G i)) t)
    (push fun i => (V.core i).atom (p t)) = _
  rw [push_before (fun i j => ((V.core i).shift (p j) : G i)),push_moved]

theorem rotate (p : Path (B × J) k) (r : Path V.limitCore.K k)
    (r' : ∀ i, Path (V.core i).K k)
    (h : ∀ t, push (fun i => (r' i t : G i)) = r t) :
    V.limitCore.rotate p r = fun t => push (fun i => (V.core i).rotate p (r' i) t) := by
  funext t
  rw [Core.rotate,← h,V.full,push_moved]
  rfl

theorem path (r : Path V.limitCore.K k) :
    ∃ r' : ∀ i, Path (V.core i).K k, ∀ t, push (fun i => (r' i t : G i)) = r t := by
  choose a ha using fun t => internal_surj (D := fun i => (V.core i).K) (r t)
  exact ⟨fun i t => a t i,ha⟩

end Fibres

end
end Multiplicity.Ultra

