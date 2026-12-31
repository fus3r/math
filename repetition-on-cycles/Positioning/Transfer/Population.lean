import Positioning.Transfer.Regular
import Positioning.Transfer.Image

/-! The population built from the actual generators, with the regular
representation pulled back along the change of coordinates. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

variable (e : N ≃ Fin n) (a : Alphabet n p)

theorem finite_total {T : Type} [Finite T] : Finite (Total m T N p) := by
  let _ : Finite (Module.Dual (ZMod p) (Triple N (ZMod p))) := dual_finite
  exact ambient_finite (I := T) (F := ZMod p) (corePerm N p) m

abbrev population (M : ℕ) : Selection.Population N (2*M) p where
  T := Label n p
  finite := @Fintype.ofFinite _ finite_total
  E := EuclideanSpace ℝ (GroupSpace M n p)
  π := (right (GroupSpace M n p)).comp (full (2*M) (Label n p) p e)
  label := label e a
  valid := accepts e p

def score (M : ℕ) (f : GroupSpace M n p → ℝ) (i : Label n p) : ℝ :=
  difference (generator M n p i) (Cayley.inc (coreAction M n p) (H M n p i)) f

set_option maxHeartbeats 600000 in
theorem part_eq (hp : 2 < p) (f : GroupSpace M n p → ℝ)
    (v : Selection.K N p × Selection.V N p) (hv : accepts e p v.2) :
    ⟪(population e a M).part (vec f) true v,vec f⟫ =
      Fintype.card (GroupSpace M n p) * score M f (label e a v) := by
  let U := population e a M
  let _ : Fintype (Total (2*M) (Label n p) N p) := U.finite
  have he := coefficient (full (2*M) (Label n p) p e) (localPart (2*M) N p (label e a v))
    (U.positive v) _ (image_part e M hp (label e a v)) (U.normalizes v) f
  have ht : full (2*M) (Label n p) p e (U.positive v) =
      generator M n p (label e a v) := image_positive e a _ v hv
  rw [ht] at he
  exact he

theorem positive_eq (U : Selection.Population N m p) (x : U.E) :
    ⟪U.op x,x⟫ = 𝔼 v, ⟪U.F x true v,x⟫ := by
  rw [Selection.Population.op,Draw.mean,avg_inner]
  have he (u : Bool) : ⟪avg (U.F x u),x⟫ = 𝔼 v, ⟪U.F x true v,x⟫ := by
    rw [avg_inner]
    cases u
    · exact expect_congr rfl fun v _ => U.symm x v
    rfl
  simp only [he,Fintype.expect_const]

end
end Multiplicity.Transfer

