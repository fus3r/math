import Positioning.Script.Twin

/-! Rotating a template, and prescribing a single signed occurrence. -/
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

variable {R : Subgroup (G × G)}

theorem rotate_test (f : Test (Base A M) J) (l : L) (g : C.K)
    (h : ∀ a o, o ∈ D.support f → Pair R (P.entry a o) (moved g (P.entry a o))) :
    Pair R (f.eval W Y l) (moved g (f.eval W Y l)) := by
  let φ : G →* G := (MulAut.conj (g:G)).toMonoidHom
  have hc : P.Covers R φ (D.support f) := fun _ _ ho => h _ _ ho
  have hv (u : Bool) : Pair R (P.v (.inr (l,u))) (φ (P.v (.inr (l,u)))) := by
    change Pair _ _ (moved _ _)
    simpa [Chart.entry] using h (.inr (l,u)) 1 (D.support_one _)
  have hy : Pair R (Y l) (φ (Y l)) := by
    rcases P.old l with hl|hl
    · rw [hl,map_one]
      exact Pair.one _
    rw [hl,map_mul,map_inv]
    exact (hv _).inv.mul (hv _)
  exact (P.tests f hc l Y hy).2

theorem rotated (b : Path (Base A M) k) (i : Path J k) (r : Path C.K k)
    (a : Fin k) (h : Pair R (P.entry (.inl (pos (b a,i a))) (D.location b a))
      (moved (r a) (P.entry (.inl (pos (b a,i a))) (D.location b a)))) :
    Pair R (C.full (zip b i) a) (C.rotate (zip b i) r a) := by
  rw [Core.rotate,P.full,moved_sign]
  exact h.oriented _

include P in
theorem choice (j : Idx A M J) (v : G) (hv : v ∈ insert (1:G) (s j)) :
    sign j.1.1.2 v ∈ P.opts (.inl (pos j)) := by
  have hx : v ∈ P.opts (.inl (pos j)) := by
    rcases hv with rfl|hv
    · exact P.one _
    rwa [P.inputs] at hv
  rw [sign]
  split
  · exact hx
  exact P.inv _ _ hx

end Data

end
end Multiplicity.Script

