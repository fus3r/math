import Positioning.Deletion.Regular
import Positioning.Deletion.Private

/-! On a right-regular semidirect product, the private projection
commutes with core shifts and has the required resampling form. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open MultiplicityAudit SemidirectProduct Cayley
variable {N K I : Type} [Group N] [Group K] [Fintype K] [Fintype N] [Fintype I]
  {α : K →* MulAut N} [Fintype (N ⋊[α] K)]

open Transfer
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fintype K] in
theorem commute (π : Rep (N ⋊[α] K) E) (D : Subgroup N)
    (hs : ∀ g x, α g x ∈ D ↔ x ∈ D) :
    Commutes (π.comp inl) D (π.comp inr) := by
  intro g x
  have hn := Layers.normalizes (fun k u hu => (hs k u).mpr hu) g
  have he := proj_commute π _ x hn
  simp only [project,Layers.proj_map π inl_injective] at he
  exact he

def leftRep (α : K →* MulAut N) [Fintype (N ⋊[α] K)] :
    Rep N (EuclideanSpace ℝ (N ⋊[α] K)) :=
  (right (N ⋊[α] K)).comp inl

def coreRep (α : K →* MulAut N) [Fintype (N ⋊[α] K)] :
    Rep K (EuclideanSpace ℝ (N ⋊[α] K)) :=
  (right (N ⋊[α] K)).comp inr

omit [Fintype K] in
theorem form_value (D : Subgroup N) [fD : Fintype D] (g : K) (f : N ⋊[α] K → ℝ) :
    value (leftRep α) D (coreRep α) (vec f) g =
      (Fintype.card (N ⋊[α] K):ℝ) *
      𝔼 d : D, pair f (fun x => f (x * (inc α D d * inr g))) := by
  have hf : fD = D.instFintypeSubtypeMemOfDecidablePred := Subsingleton.elim _ _
  subst fD
  rw [value,project,LocalMix.proj,inner_avg,mul_expect]
  refine Fintype.expect_equiv (Equiv.refl D) _ _ fun d => ?_
  rw [real_inner_comm]
  change ⟪right _ (inl (d:N)) (right _ (inr g) (vec f)),vec f⟫ = _
  rw [← Multiplicity.action,right_pair]
  rfl

end
end Multiplicity.Deletion

