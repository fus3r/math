import Positioning.Script.Expression
import Positioning.Multiplicity.Damping

/-! Separate two surviving slot tests by specializing both inputs of
one slot to the identity, with every sample input unchanged. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

namespace Data
variable {W : Walk G (Base A M) J} {D : Directions A B M}
    {C : Core W.joint} {Y : L → G} {s : Idx A M J → Set G}
    (P : Data D C Y s)

abbrev Place (D : Directions A B M) (f : Test (Base A M) J) (L : Type) :=
  Picks A M J L × ↥(D.support f)

def mask (l : L) : Picks A M J L → Option C.K
  | .inl _ => some 1
  | .inr (j,_) => if j = l then none else some 1

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L]

theorem distinct {S : Finset (Op A B)} (h : P.Rule S) (f : Test (Base A M) J)
    (hs : D.support f ⊆ S) : Distinct (f.eval W Y) := by
  intro i j hij _ hj he
  let F : Pattern A B (Picks A M J L) (Place D f L) := ⟨Prod.fst, fun a => a.2.val⟩
  let r (a : Place D f L) := mask (C := C) i a.1
  let y (a : Place D f L) := shiftBy C.K (r a) (P.entry a.1 a.2.val)
  obtain ⟨R,hr,hR⟩ := h F (fun a => hs a.2.property) r y
    ⟨fun a b ha => congrArg (mask (C := C) i) (show F.label a = F.label b from (Prod.mk.inj ha).1),fun _ => .inr rfl⟩
  have hh (a : Picks A M J L) (o : Op A B) (ho : o ∈ D.support f) :
      Pair R (P.entry a o) (shiftBy C.K (mask (C := C) i a) (P.entry a o)) :=
    hr (a,⟨o,ho⟩)
  have hc : P.Covers R (MonoidHom.id G) (D.support f) := by
    intro a o ho
    simpa [mask,shiftBy] using hh (.inl a) o ho
  have hv (l : L) (u : Bool) :
      Pair R (P.v (.inr (l,u))) (if l = i then 1 else P.v (.inr (l,u))) := by
    have hu := hh (.inr (l,u)) 1 (D.support_one f)
    by_cases hl : l = i <;> simpa [mask,Chart.entry,shiftBy,hl] using hu
  have ha (l : L) : Pair R (Y l) (if l = i then 1 else Y l) := by
    rcases P.old l with hl|hl
    · simpa [hl] using Pair.one R
    rw [hl]
    by_cases he : l = i <;> simpa [he] using (hv l false).inv.mul (hv l true)
  have hi : Pair R (Y i) 1 := by simpa using ha i
  have hj' : Pair R (Y j) (Y j) := by simpa [hij.symm] using ha j
  have hx : Pair R (f.eval W Y i) (f.eval W (fun _ : L => 1) i) :=
    (P.tests f hc i _ hi).2
  rw [erasure] at hx
  exact hj (Pair.agree hR (P.tests f hc j Y hj').2 hx he.symm)

end Data

end
end Multiplicity.Script

