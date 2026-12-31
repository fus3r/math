import Positioning.Multiplicity.Core
import Positioning.Multiplicity.Paths

/-!
Applying detachment to the actual base and duplicate alphabets.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Stack
variable {A : Type*} [DecidableEq A] (dir : B → A × Bool) {k : ℕ}

theorem projected_height (p : Path (B × J) k) :
    height (fun a : B × J => dir a.1) p = height dir (fun i => (p i).1 : Path B k) := by
  let P := tree (fun a : B × J => dir a.1)
  let Q := tree dir
  have he (n : ℕ) : P.node 1 p n = Q.node 1 (fun i => (p i).1 : Path B k) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Projection.node,Projection.node,ih]
      split
      · rfl
      · rfl
  suffices hh : (height (fun a : B × J => dir a.1) p).H =
      (height dir (fun i => (p i).1 : Path B k)).H by
    generalize height (fun a : B × J => dir a.1) p = S at *
    generalize height dir (fun i => (p i).1 : Path B k) = T at *
    cases S; cases T; congr
  exact funext fun n => congrArg (fun x : FreeGroup A => x.toWord.length) (he n)

namespace Core
variable {I : Type*} {U : Channel G I} (C : Core U) (d : I → A × Bool) (N : ℕ) (Y : L → G)

theorem clean (p : Path I k) (t : Fin k) (ht : t ∉ (height d p).bad N)
    (l : L) (D : Finset (Fin k)) :
    (C.variations d N Y k).active (insert t D) l p =
    (C.variations d N Y k).active D l p := by
  ext i
  apply not_iff_not.mp
  rw [Variations.inactive_iff,Variations.inactive_iff]
  refine (C.inactive d N Y (insert t D) l p i (p i)).trans ?_
  refine Iff.trans ?_ (C.inactive d N Y D l p i (p i)).symm
  simp only [rot,key_insert d ht]

variable {W : Walk G B J} (M : Core W.joint)

def activity (k : ℕ) := (M.variations (fun a : B × J => dir a.1) N Y k).active

theorem invisible :
    W.joint.Invisible Y (cuts (tree dir) N) (M.activity dir N Y k) := by
  intro l p _ _ t ht D
  exact M.clean _ N Y p t (by rwa [projected_height]) l D

theorem predictable [DecidableEq B] [DecidableEq J] [Fintype B] [Fintype J]
    {rev : Equiv.Perm (B × J)} (hr : ∀ i, M.H (rev i) = M.H i) :
    W.joint.Predictable Y rev (Quiet M.H) (M.activity dir N Y k) :=
  Variations.predict _ _ _ (M.includes _ _ _) hr

end Core

end
end Multiplicity

