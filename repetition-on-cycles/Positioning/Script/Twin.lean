import Positioning.Script.Distinct

/-! The two comparison paths and the older occurrences of a template
share a single catalogue. A repeated key implies a repeated projected
edge, even for letters of opposite sign. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

namespace Data

abbrev Twin (D : Directions A B M) (f : Test (Base A M) J) (L : Type) (k : ℕ) :=
  Place D f L ⊕ (Bool × Fin k)

variable (D : Directions A B M) (f : Test (Base A M) J) (L : Type)
  (b : Path (Base A M) k) (i j : Path J k)

def side (i j : Path J k) (u : Bool) : Path J k := if u then j else i

def duo : Pattern A B (Picks A M J L) (Twin D f L k) where
  label := Sum.elim Prod.fst fun p => .inl (pos (b p.2,side i j p.1 p.2))
  op := Sum.elim (fun p => p.2.val) fun p => D.location b p.2

def motion {K : Type} (g : K) (r : Path K k) : Twin D f L k → Option K :=
  Sum.elim (fun _ => some g) fun p => some (r p.2)

variable [DecidableEq A]
local notation "F" => duo D f L b i j
local notation "E" => Core.projDir (B := Base A M) (J := J) Prod.fst

theorem near {p : Place D f L} {a : Bool × Fin k}
    (h : Frames.key F (.inl p) = Frames.key F (.inr a)) :
    (tail E (zip b i) a.2).toWord.length ≤ D.radius f := by
  have hh : Frames.proj p.2.val = Frames.proj (D.location b a.2) := (Prod.mk.inj h).2
  rw [← D.proj_location,← hh]
  exact le_sup (f := fun o => (Frames.proj o).toWord.length) p.2.property

theorem repeats {a d : Bool × Fin k}
    (h : Frames.key F (.inr a) = Frames.key F (.inr d)) :
    sameEdge E (zip b i) a.2 d.2 ∧ side i j a.1 a.2 = side i j d.1 d.2 := by
  have hl := Sum.inl.inj (Prod.mk.inj h).1
  refine ⟨⟨?_,congrArg (fun x => x.1.1) hl⟩,congrArg Prod.snd hl⟩
  rw [← D.proj_location,← D.proj_location]
  exact (Prod.mk.inj h).2

theorem coherent {K : Type} (g : K) (r : Path K k)
    (h : ∀ a, (tail E (zip b i) a).toWord.length ≤ D.radius f → r a = g)
    (he : ∀ a d, sameEdge E (zip b i) a d → r a = r d)
    (a d : Twin D f L k) (hh : Frames.key F a = Frames.key F d) :
    motion D f L g r a = motion D f L g r d := by
  rcases a with a|a <;> rcases d with d|d
  · rfl
  · exact congrArg some (h d.2 (near D f L b i j hh)).symm
  · exact congrArg some (h a.2 (near D f L b i j hh.symm))
  exact congrArg some (he _ _ (repeats D f L b i j hh).1)

theorem alone (t : Fin k) (hn : i t ≠ j t)
    (hl : D.radius f < (tail E (zip b i) t).toWord.length)
    (hu : ∀ a, sameEdge E (zip b i) t a → t = a) :
    Frames.Isolated F (.inr (false,t)) := by
  rintro (p|⟨u,a⟩) hh
  · exact (hl.not_ge (near D f L b i j hh)).elim
  obtain ⟨he,hv⟩ := repeats D f L b i j hh.symm
  have ht : t = a := hu _ he
  subst a
  cases u
  · rfl
  exact (hn hv).elim

end Data

end
end Multiplicity.Script

