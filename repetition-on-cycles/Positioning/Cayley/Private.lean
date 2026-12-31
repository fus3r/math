import Positioning.Cayley.Coset

/-! The projection term under a right step with the same core shift. -/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

open SemidirectProduct MultiplicityAudit
variable {N K V : Type*} [Group N] [Group K] {α : K →* MulAut N}

def inc (α : K →* MulAut N) (H : Subgroup N) : H →* N ⋊[α] K := inl.comp H.subtype

def pureShift (α : K →* MulAut N) (b : K) : N ⋊[α] K := inr b

theorem private_step {s : N ⋊[α] K} {H : Subgroup N} (h : s.left ∈ H) (d : H) :
    inc α H d * s = inc α H (d * ⟨s.left,h⟩) * pureShift α s.right := by
  apply SemidirectProduct.ext
  · change (d : N) * α 1 s.left =
      ((d * (⟨s.left,h⟩ : H) : H) : N) * α 1 1
    rw [map_one,map_one,mul_one,Subgroup.coe_mul]
    rfl
  · rfl

variable [Fintype N] [Fintype K]

theorem projected_step {H : Subgroup N} [Fintype H] {s : N ⋊[α] K}
    (h : s.left ∈ H) (f : N × K → ℝ) (x : N ⋊[α] K) :
    (cosetSample equivProd (inc α H)).avg (f ∘ fun z => (z.1,z.2*s.right)) (equivProd x) =
      𝔼 d, f (equivProd (x * inc α H d * s)) := by
  symm
  refine Fintype.expect_equiv (Equiv.mulRight (⟨s.left,h⟩ : H)) _ _ fun d => ?_
  rw [mul_assoc,private_step h,← mul_assoc]
  let y := x * inc α H (d * ⟨s.left,h⟩)
  change f ((y.left * α y.right 1),y.right * s.right) = f (y.left,y.right * s.right)
  rw [map_one,mul_one]

variable [Fintype V] [Fintype (N ⋊[α] K)]

theorem regular_compares (s : V × K → N ⋊[α] K) (H : V × K → Subgroup N)
    [∀ i, Fintype (H i)] (ha : ∀ i, (s i).left ∈ H i) (hb : ∀ i, (s i).right = i.2)
    {δ : ℝ} (h : RegularBound s (D := fun i => H i) (fun i => inc α (H i)) δ) :
    Compares (stepIn equivProd s) (fun i => cosetSample equivProd (inc α (H i)))
      (fun i z => (z.1,z.2*i.2)) δ := by
  apply h.compares
  intro i f x
  simpa only [hb] using projected_step (ha i) f x

end
end Cayley

