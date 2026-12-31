import Positioning.Draw.Variance

/-! Marginal and pair laws of the sampled inputs. The block
parameters are shared by all indices, but for distinct base letters
the shifts are independent even after conditioning on those parameters. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J L K R Z E : Type} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Ω (A M J L K R Z : Type) := ((A → K) × Z) × (Picks A M J L → R)

def shift (h : Z → M → K) (P : Ω A M J L K R Z) (a : A) (m : M) := P.1.1 a * h P.1.2 m

def entry (h : Z → M → K) (m : M) (j : J) (P : Ω A M J L K R Z) (a : A) :=
  (shift h P a m, P.2 (.inl ((a,m),j)))

variable [Fintype A] [Fintype M] [Fintype J] [Fintype L] [Fintype K] [Fintype R] [Fintype Z]
    [Nonempty R] [Nonempty Z] [DecidableEq A] [DecidableEq M] [DecidableEq J] [DecidableEq L]

variable (h : Z → M → K) (m : M) (j : J)
omit [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J] in
theorem base (a : A) : Uniform (fun x : (A → K) × Z => x.1 a * h x.2 m) := by
  intro u
  rw [Cayley.mean_prod,expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Z) (𝔼 k, u k))
  apply expect_congr rfl
  intro z _
  exact ((Uniform.equiv (Equiv.mulRight (h z m))).comp (Uniform.eval a)) u

omit [Fintype M] [Fintype J] [DecidableEq M] [DecidableEq J] in
theorem bases (a b : A) (hab : a ≠ b) :
    Uniform (fun x : (A → K) × Z => (x.1 a * h x.2 m,x.1 b * h x.2 m)) := by
  intro u
  rw [Cayley.mean_prod,expect_comm]
  refine Eq.trans ?_ (Fintype.expect_const (ι := Z) (𝔼 k, u k))
  apply expect_congr rfl
  intro z _
  let e := Equiv.mulRight (h z m)
  exact ((Uniform.equiv (e.prodCongr e)).comp (Uniform.two a b hab)) u

theorem single (a : A) : Uniform (fun P : Ω A M J L K R Z => entry h m j P a) :=
  (base h m a).prod (Uniform.eval (I := Picks A M J L) (.inl ((a,m),j)))

theorem pair (a b : A) (hab : a ≠ b) :
    Uniform (fun P : Ω A M J L K R Z => (entry h m j P a,entry h m j P b)) := by
  let i : A → Picks A M J L := fun c => .inl ((c,m),j)
  have he : i a ≠ i b := by simp [i,hab]
  exact (Uniform.equiv (Equiv.prodProdProdComm K K R R)).comp
    ((bases h m a b hab).prod (Uniform.two _ _ he))

theorem input (i : Picks A M J L) : Uniform (fun P : Ω A M J L K R Z => P.2 i) :=
  (Uniform.eval i).comp Uniform.snd

theorem old (l : L) : Uniform (fun P : Ω A M J L K R Z =>
    (P.2 (.inr (l,false)),P.2 (.inr (l,true)))) :=
  (Uniform.two _ _ (by simp)).comp Uniform.snd

end
end Multiplicity.Draw

