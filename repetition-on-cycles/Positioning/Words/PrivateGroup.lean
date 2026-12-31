import Positioning.Words.Construction
import Positioning.Cayley.Private

/-!
The private subgroup for a label contains exponentials of all symmetric
triples, including those outside the admissible alphabet. It is
preserved by the whole core.
-/
namespace Multiplicity.Words.Construction
noncomputable section

variable (M n p : ℕ) [Fact p.Prime]

def symmetricInputs : Set (V n p) := {v | v.2.1.IsSymm ∧ v.2.2.IsSymm}

open scoped Classical in
def single (i : Label n p) (v : V n p) : Private M n p :=
  letter (2*M) i (coordinates (ZMod p) v)

def H (i : Label n p) : Subgroup (Private M n p) :=
  Subgroup.closure (single M n p i '' symmetricInputs n p)

theorem left_mem (i : Label n p) : (generator M n p i).left ∈ H M n p i :=
  Subgroup.subset_closure ⟨i.1.val,⟨i.1.property.symmQ,i.1.property.symmR⟩,rfl⟩

abbrev coreAction := action (π n p) (2*M) (Label n p) (ZMod p)

open scoped Classical in
theorem stable (i : Label n p) (g : K n p) (x : Private M n p)
    (hx : x ∈ H M n p i) : coreAction M n p g x ∈ H M n p i := by
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    refine Subgroup.subset_closure ⟨tripleAction _ _ g v,⟨symmetry hv.1 _,symmetry hv.2 _⟩,?_⟩
    unfold coreAction single π
    rw [act_letter,move_coord]
  | one => rw [map_one]; apply Subgroup.one_mem
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact Subgroup.mul_mem _ h₁ h₂
  | inv _ _ h => rw [map_inv]; exact Subgroup.inv_mem _ h

theorem private_iff (i : Label n p) (g : K n p) (x : Private M n p) :
    coreAction M n p g x ∈ H M n p i ↔ x ∈ H M n p i := by
  refine ⟨fun h => ?_,stable M n p i g x⟩
  have he := stable M n p i g⁻¹ _ h
  simpa only [← MulAut.mul_apply,← map_mul,inv_mul_cancel,map_one,MulAut.one_apply] using he

scoped instance privateFintype : Fintype (Private M n p) :=
  @Fintype.ofFinite _ (finite_private _ _ _)

scoped instance spaceFintype : Fintype (GroupSpace M n p) :=
  @Fintype.ofFinite _ (finite_ambient _ _ _)

scoped instance subgroupFintype : Fintype (subgroup M n p) :=
  @Fintype.ofFinite _ (finite_group _ _ _)

scoped instance alphabetFintype : Fintype (Alphabet n p) := Fintype.ofFinite _

scoped instance hFintype (i : Label n p) : Fintype (H M n p i) := Fintype.ofFinite _

def Bound (δ : ℝ) : Prop :=
  Cayley.RegularBound (generator M n p) (D := fun i => H M n p i)
    (fun i => Cayley.inc (coreAction M n p) (H M n p i)) δ

end
end Multiplicity.Words.Construction

