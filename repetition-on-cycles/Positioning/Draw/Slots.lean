import Positioning.Draw.Residual

/-! A single shift suffices for all old pairs. Choose a large
conditional mean first. The score needs a lower bound in expectation
only, so cross-slot independence is unnecessary. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {A M J L K R Z E : Type} [Group K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [Fintype K] [Fintype R] [Nonempty R]
    (F : Bool → K × R → E)

omit [Nonempty R] in
theorem large {x : E} (hx : ‖x‖ = 1) (hs : ∀ i, ⟪F false i,x⟫ = ⟪F true i,x⟫)
    {a δ : ℝ} (hd : 0 < δ) (ha : δ ≤ |a|) (he : mean F = a • x) :
    ∃ b : K, δ^2 ≤ ‖avg (fun v => F true (b,v))‖^2 := by
  have ht : ⟪mean F,x⟫ = ⟪avg (F true),x⟫ := by
    have hu (u : Bool) : ⟪avg (F u),x⟫ = ⟪avg (F true),x⟫ := by
      cases u
      · simp only [avg_inner,hs]
      · rfl
    rw [mean,avg_inner]
    simp only [hu,Fintype.expect_const]
  have h₀ : δ ≤ ‖avg (F true)‖ := by
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hx,one_pow,mul_one] at ht
    rw [ht] at ha
    simpa [hx] using ha.trans (abs_real_inner_le_norm _ x)
  obtain ⟨b,_,h⟩ := exists_max_image univ
    (fun k : K => ‖avg (fun v => F true (k,v))‖^2) univ_nonempty
  refine ⟨b,(pow_le_pow_left₀ hd.le h₀ 2).trans ?_⟩
  rw [avg_prod]
  exact (jensen _).trans (expect_bound fun k => h k (mem_univ _))

variable [Fintype L] (b : K) (e : R ≃ R)

def score (P : Ω A M J L K R Z) := 𝔼 l : L,
  ⟪F true (b,e (P.2 (.inr (l,false)))),F true (b,e (P.2 (.inr (l,true))))⟫

variable [Nonempty L]

omit [Group K] [Fintype K] [Fintype R] [Nonempty R] in
theorem score_bound (hf : ∀ u v, ‖F u v‖ ≤ 1) (P : Ω A M J L K R Z) :
    score F b e P ≤ 1 := by
  apply expect_bound
  intro l
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _ _)).trans (hf _ _)))

variable [Fintype A] [Fintype M] [Fintype J] [Fintype Z] [Nonempty Z]
  [DecidableEq A] [DecidableEq M] [DecidableEq J] [DecidableEq L]

theorem score_mean : (𝔼 P : Ω A M J L K R Z, score F b e P) =
    ‖avg (fun v => F true (b,v))‖^2 := by
  unfold score
  rw [expect_comm,avg_sq]
  refine Eq.trans ?_ (Fintype.expect_const (ι := L) _)
  apply expect_congr rfl
  intro l _
  have hh := (Uniform.equiv (e.prodCongr e)).comp
    (old (A := A) (M := M) (J := J) (K := K) (Z := Z) l)
  refine Eq.trans (hh fun z => ⟪F true (b,z.1),F true (b,z.2)⟫) ?_
  rw [Cayley.mean_prod]

end
end Multiplicity.Draw

