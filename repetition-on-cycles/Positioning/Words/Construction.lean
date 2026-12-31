import Positioning.Words.Cyclic
import Positioning.Words.Finite
import Positioning.Cayley.Generated
import Mathlib.Algebra.Field.ZMod

/-!
Explicit finite groups for every positive M and every sufficiently
large prime. The labels are all admissible triples and all core shifts.
The generating set is restricted to the subgroup it generates.
-/
namespace Multiplicity.Words
open Cayley MultiplicityAudit
noncomputable section

theorem char_ok {F : Type*} [Field F] {m p : ℕ} [CharP F p] (hp : m < p) :
    CharOK F m :=
  fun k hk hkm he => Nat.not_dvd_of_pos_of_lt hk (hkm.trans_lt hp)
    ((CharP.cast_eq_zero_iff F p k).mp he)

theorem dual_finite {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Finite V] [Finite F] : Finite (Module.Dual F V) :=
  Finite.of_injective (fun d : Module.Dual F V => (d : V → F)) LinearMap.coe_injective

theorem ambient_finite {I D F K : Type*} [Field F] [Group K] [Finite I]
    [Finite F] [Finite D] [Finite K] (π : K →* Equiv.Perm D) (m : ℕ) :
    Finite (Ambient π m I F) := Finite.of_equiv _ SemidirectProduct.equivProd.symm

namespace Construction

variable (M n p : ℕ) [Fact p.Prime]

abbrev K := CoreGroup (Fin n) (ZMod p)
abbrev V := Triple (Fin n) (ZMod p)
abbrev D := Module.Dual (ZMod p) (V n p)
abbrev Alphabet := {x : V n p // Admissible x}
abbrev Label := Alphabet n p × K n p
abbrev π := dualPerm (tripleAction (Fin n) (ZMod p))
abbrev Private := Record (2*M) (Label n p) (D n p) (ZMod p)
abbrev GroupSpace := Ambient (π n p) (2*M) (Label n p) (ZMod p)

def input (i : Label n p) : D n p → ZMod p := coordinates (ZMod p) i.1.val

open scoped Classical in
def generator : Label n p → GroupSpace M n p :=
  gens (π n p) (2*M) (input n p) Prod.snd

abbrev subgroup := Subgroup.closure (Set.range (generator M n p))
def generating : Label n p → subgroup M n p := inGenerated (generator M n p)

theorem generated : Subgroup.closure (Set.range (generating M n p)) = ⊤ :=
  generates _

theorem alphabet_nonempty (h : n ≤ p) : Nonempty (Alphabet n p) := by
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (ZMod p) by simpa [ZMod.card])
  exact ⟨⟨_,example_input d.injective⟩⟩

theorem finite_private : Finite (Private M n p) := by
  let _ : Finite (D n p) := dual_finite
  infer_instance

theorem finite_ambient : Finite (GroupSpace M n p) := by
  let _ : Finite (D n p) := dual_finite
  exact ambient_finite _ _

theorem finite_group : Finite (subgroup M n p) := by
  let _ := finite_ambient M n p
  infer_instance

variable [NeZero n]

open scoped Classical in
theorem minimal_ambient (hM : 0 < M) (hp : 2*M < p) :
    Cayley.Minimal M (generator M n p) :=
  Words.minimal _ _ _ hM (char_ok hp) fun i => i.1.property.free

open scoped Classical in
theorem minimal_generated (hM : 0 < M) (hp : 2*M < p) :
    Cayley.Minimal M (generating M n p) :=
  restrict_minimal _ (minimal_ambient M n p hM hp)

end Construction

end
end Multiplicity.Words

