import Positioning.Models.Signed
import Positioning.Multiplicity.Single

/-! Locating each positive private input in an oriented path. The
negative occurrence is based at the far endpoint of the step. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

theorem before_map (f : G →* H) (p : Path G k) (t : Fin k) :
    f (before p t) = before (fun i => f (p i)) t := by
  induction k with
  | zero => exact t.elim0
  | succ k ih =>
    cases t using Fin.cases with
    | zero => simp
    | succ t => rw [before_succ,map_mul,before_succ,ih]

structure Directions (A B M : Type) where
  token : A × M → Op A B
  symbol : ∀ j, Frames.proj (token j) = FreeGroup.of j.1

def sign (t : Bool) (x : G) := if t then x else x⁻¹

namespace Directions
variable (D : Directions A B M)

def dir (b : Base A M) : Op A B := sign b.1.2 (D.token (b.1.1,b.2))

def offset (b : Base A M) : Op A B := if b.1.2 then 1 else D.dir b

def location (b : Path (Base A M) k) (t : Fin k) : Op A B :=
  before (fun j => D.dir (b j)) t * D.offset (b t)

theorem proj_dir (b : Base A M) : Frames.proj (D.dir b) = FreeGroup.mk [b.1] := by
  rcases b with ⟨⟨a,_|_⟩,m⟩
  · simp only [dir,sign,Bool.false_eq_true,↓reduceIte,map_inv,D.symbol,
      FreeGroup.of,FreeGroup.inv_mk]
    rfl
  · exact D.symbol _

variable [DecidableEq A]

theorem proj_prefix (b : Path (Base A M) k) (j : Path J k) (t : Fin k) :
    Frames.proj (before (fun d => D.dir (b d)) t) =
      word (Core.projDir Prod.fst) (zip b j) t := by
  cases k with
  | zero => exact t.elim0
  | succ k =>
    induction t using Fin.induction with
    | zero => rw [before_zero,map_one]; rfl
    | succ t ih =>
      rw [before_next,map_mul,ih,D.proj_dir]
      exact ((tree (Core.projDir Prod.fst)).node_step 1 (zip b j) t.castSucc).symm

theorem proj_location (b : Path (Base A M) k) (j : Path J k) (t : Fin k) :
    Frames.proj (D.location b t) = tail (Core.projDir Prod.fst) (zip b j) t := by
  rw [location,map_mul,D.proj_prefix b j,offset,tail,atTail]
  change _ = word _ _ (if (b t).1.2 then t.val else t.val+1)
  split
  · rw [map_one,mul_one]
  rw [D.proj_dir]
  exact ((tree (Core.projDir Prod.fst)).node_step 1 (zip b j) t).symm

end Directions

end
end Multiplicity.Script

