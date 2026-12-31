import Positioning.Multiplicity.Series
import Positioning.Multiplicity.Rebase
import Positioning.Multiplicity.Prediction

/-!
The private and core decomposition in the normalizer quotient.
Only the core must stabilize every private subgroup.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I : Type*} {k : ℕ}

theorem before_subgroup (H : Subgroup G) (p : Path H k) (t : Fin k) :
    (↑(before p t) : G) = before (fun i => (p i : G)) t := by
  induction k with
  | zero => exact t.elim0
  | succ k ih =>
    cases t using Fin.cases with
    | zero => simp
    | succ i => rw [before_succ, before_succ,Subgroup.coe_mul,ih]

theorem Quiet.transport_core {H : I → Subgroup G} {y : G} {i : I} (h : Quiet H y i)
    {g : G} (hg : Preserves (H i) g) : Quiet H (transport g y) i := by
  intro d hd
  rw [← transport_mul,show g*d = (g*d*g⁻¹)*g by group,transport_mul,h _ (hg.conjugate hd)]

structure Core (U : Channel G I) where
  K : Subgroup G
  shift : I → K
  H : I → Subgroup G
  atom : I → G
  atom_mem : ∀ i, atom i ∈ H i
  factor : ∀ i, U.step i = atom i * shift i
  stable : ∀ i (g : K), Preserves (H i) (g : G)

namespace Core
variable {I A : Type*} {U : Channel G I} {k : ℕ} (C : Core U)
    [DecidableEq A] (dir : I → A × Bool) (N : ℕ) (Y : L → G)

open Stack

def shifts (p : Path I k) : Path C.K k := fun i => C.shift (p i)
def masked (D : Finset (Fin k)) (p : Path I k) : Path C.K k := fun i =>
  if i ∈ D then C.shift (p i) else 1

def apply (p : Path I k) (s : Path C.K k) : Path G k := fun i => moved (s i) (C.atom (p i))

def variations (k : ℕ) : Variations G I L (Key k → C.K) k where
  privateGroup := C.H
  old _ l ω := moved (ω none) (Y l)
  factors D p ω := C.apply p (fun i => ω (key dir N D p i) * before (C.masked D p) i)
  localize D p z hp ω i hi := by
    have hu : C.masked D p = C.masked D z := by
      funext a
      by_cases h : a ∈ D
      · simp [masked,h,hp _ h]
      · simp [masked,h]
    simp only [apply, key_local dir hp,hu,hi]
  mem _ p _ i := (C.stable (p i) _).conjugate (C.atom_mem _)

def rot (D : Finset (Fin k)) (p : Path I k) (ω : Key k → C.K) :=
  C.apply p (fun i => ω (key dir N D p i) * before (C.shifts p) i)

def full (p : Path I k) := C.apply p (fun i => before (C.shifts p) i)

theorem full_eq (p : Path I k) :
    C.full p = privatePath (fun i => C.atom (p i)) (fun i => (C.shift (p i) : G)) := by
  funext i
  simp only [full,apply,before_subgroup,shifts,privatePath]

theorem initial (p : Path I k) (t : Fin k) :
    U.initial p t = before (C.full p) t * (before (C.shifts p) t : C.K) := by
  simp only [Channel.initial,C.factor,split_prefix,C.full_eq,before_subgroup,shifts]

theorem route (p : Path I k) :
    U.route p = join (C.full p) * join (fun i => (C.shift (p i) : G)) := by
  simp only [Channel.route,C.factor,split_full,C.full_eq]

theorem inactive (D : Finset (Fin k)) (l : L) (p : Path I k) (t : Fin k) (a : I) :
    (∀ ω, Quiet C.H
      (state (moved (ω none) (Y l)) ((C.variations dir N Y k).factors D p ω) t) a) ↔
    (∀ ω, Quiet C.H
      (state (moved (ω none) (Y l)) (C.rot dir N D p ω) t) a) := by
  apply forall_frame dir (P := fun h u => Quiet C.H (state (moved h (Y l)) (C.apply p u) t) a)
    (u := C.masked D p) (v := C.shifts p) (D := D) _ p N
  exact fun i hi => ite_eq_left hi

theorem includes : (C.variations dir N Y k).Includes U Y := by
  intro D l p t a h
  have he := (C.inactive dir N Y D l p t a).mp h (fun _ => 1)
  simp only [Subgroup.coe_one,moved_one,rot,one_mul] at he
  rw [C.initial,transport_mul]
  exact he.transport_core (C.stable _ _)

end Core

end
end Multiplicity

