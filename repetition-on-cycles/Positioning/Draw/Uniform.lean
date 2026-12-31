import Positioning.Models.Signed

/-! Uniform finite laws, their products and two distinct coordinates
of a uniformly sampled function. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {I Ω X Y Z V E : Type} [Fintype I] [Fintype Ω] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Uniform (f : Ω → X) : Prop := ∀ g : X → ℝ, (𝔼 i, g (f i)) = 𝔼 x, g x

namespace Uniform
variable {f : Ω → X} {g : X → Y}

theorem equiv (e : Ω ≃ X) : Uniform e :=
  fun h => Fintype.expect_equiv e _ h fun _ => rfl

theorem comp (h : Uniform g) (hf : Uniform f) : Uniform (fun i => g (f i)) := by
  intro u
  rw [← h u]
  exact hf (u ∘ g)

theorem vec (h : Uniform f) (z : X → E) : avg (fun i => z (f i)) = avg z := by
  apply ext_inner_right ℝ
  intro v
  rw [avg_inner,avg_inner]
  exact h fun x => ⟪z x,v⟫

theorem prod {h : Y → Z} (hf : Uniform f) (hh : Uniform h) :
    Uniform (fun i : Ω × Y => (f i.1,h i.2)) := by
  intro u
  rw [Cayley.mean_prod,Cayley.mean_prod u]
  refine Eq.trans ?_ (hf fun x => 𝔼 z, u (x,z))
  exact expect_congr rfl fun i _ => hh fun z => u (f i,z)

theorem fst [Nonempty Y] : Uniform (Prod.fst : X × Y → X) := by
  intro u
  rw [Cayley.mean_prod]
  simp only [Fintype.expect_const]

theorem snd [Nonempty X] : Uniform (Prod.snd : X × Y → Y) := by
  intro u
  rw [Cayley.mean_prod]
  exact Fintype.expect_const (ι := X) (𝔼 y, u y)

variable [DecidableEq I] [Nonempty X]

theorem eval (i : I) : Uniform (fun v : I → X => v i) :=
  fst.comp (equiv (Equiv.piSplitAt i (fun _ => X)))

theorem two (i j : I) (h : i ≠ j) : Uniform (fun v : I → X => (v i,v j)) := by
  let k : {j // j ≠ i} := ⟨j,h.symm⟩
  exact ((equiv (Equiv.refl X)).prod (eval k)).comp (equiv (Equiv.piSplitAt i (fun _ => X)))

end Uniform

end
end Multiplicity.Draw

