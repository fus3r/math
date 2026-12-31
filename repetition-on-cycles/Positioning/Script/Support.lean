import Positioning.Script.Change

/-! A finite vocabulary for each template and path length. At stage q
all base paths of length at most q are included, independently of the
private labels and of the core dimension. -/
namespace Multiplicity.Script
open Models Stack Finset
open Frames (Op Pattern)
open scoped BigOperators Classical
noncomputable section

variable {A B M J L I G H : Type} [Group G] [Group H] {k : ℕ}

namespace Directions
variable (D : Directions A B M)

def places (b : Path (Base A M) k) : Finset (Op A B) := univ.image (D.location b)

def support : Test (Base A M) J → Finset (Op A B)
  | .start => {1}
  | .compare f b _ _ => support f ∪ D.places b

theorem support_one (f : Test (Base A M) J) : 1 ∈ D.support f := by
  induction f with
  | start => simp [support]
  | compare f b i j ih => exact mem_union_left _ ih

variable [Fintype A] [Fintype M]

def vocab (q : ℕ) : Finset (Op A B) :=
  insert 1 ((range (q+1)).biUnion fun n => univ.biUnion fun b : Path (Base A M) n => D.places b)

theorem one_mem (q : ℕ) : 1 ∈ D.vocab q := mem_insert_self _ _

theorem places_sub {q : ℕ} (h : k ≤ q) (b : Path (Base A M) k) : D.places b ⊆ D.vocab q :=
  fun _ ho => mem_insert_of_mem (mem_biUnion.mpr
    ⟨k,mem_range.mpr (by omega),mem_biUnion.mpr ⟨b,mem_univ _,ho⟩⟩)

open Filter in
theorem supported (f : Test (Base A M) J) : ∀ᶠ q in atTop, D.support f ⊆ D.vocab q := by
  induction f with
  | start =>
    exact Eventually.of_forall fun q => singleton_subset_iff.mpr (D.one_mem q)
  | @compare f n b i j ih =>
    filter_upwards [ih,eventually_ge_atTop n] with q hf hn
    exact union_subset hf (D.places_sub hn b)

omit [Fintype A] [Fintype M] in
def radius [DecidableEq A] (f : Test (Base A M) J) :=
  (D.support f).sup fun o => (Frames.proj o).toWord.length

end Directions

end
end Multiplicity.Script

