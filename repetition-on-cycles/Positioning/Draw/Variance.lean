import Positioning.Draw.Uniform

/-! Second moment of a pairwise uniform sample of a real vector.
The variance bound only pays for equal sample indices. -/
namespace Multiplicity.Draw
open Models Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {I Ω X Y Z V E : Type} [Fintype I] [Fintype Ω] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem jensen [Nonempty X] (f : X → E) : ‖avg f‖^2 ≤ 𝔼 x, ‖f x‖^2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_avg f) 2).trans (Cayley.mean_sq _)

theorem spread [Nonempty X] (f : X → E) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 x, ‖f x - avg f‖^2) ≤ 1 := by
  simp only [norm_sub_sq_real,expect_add_distrib,expect_sub_distrib,
    ← mul_expect,Fintype.expect_const,← avg_inner,real_inner_self_eq_norm_sq]
  have hu : (𝔼 x, ‖f x‖^2) ≤ 1 := expect_bound fun x => by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
  linarith [sq_nonneg ‖avg f‖]

theorem off [Nonempty X] (f : X → E) (a b : Ω → X)
    (h : Uniform (fun i => (a i,b i))) :
    (𝔼 i, ⟪f (a i) - avg f,f (b i) - avg f⟫) = 0 := by
  let g x := f x - avg f
  have he : avg g = 0 := by rw [show avg g = avg f - avg (fun _ : X => avg f) from
    avg_sub _ _,avg_const,sub_self]
  refine Eq.trans (h fun z => ⟪g z.1,g z.2⟫) ?_
  rw [Cayley.mean_prod]
  simp only [← inner_avg,he,inner_zero_right,Fintype.expect_const]

theorem variance [Nonempty X] [Nonempty I] (f : X → E) (hf : ∀ x, ‖f x‖ ≤ 1)
    (v : Ω → I → X) (hu : ∀ a, Uniform (fun i => v i a))
    (hi : ∀ a b, a ≠ b → Uniform (fun i => (v i a,v i b))) :
    (𝔼 i, ‖avg (fun a => f (v i a)) - avg f‖^2) ≤ 1 / Fintype.card I := by
  have he (i : Ω) : avg (fun a => f (v i a)) - avg f =
      avg (fun a => f (v i a) - avg f) := by rw [avg_sub,avg_const]
  simp only [he,avg_sq]
  rw [expect_comm]
  apply expect_bound
  intro a
  rw [expect_comm]
  have ht : (𝔼 b : I, if a = b then (1:ℝ) else 0) = 1/Fintype.card I := by
    simp
  refine le_trans ?_ ht.le
  apply expect_le_expect
  intro b _
  by_cases hab : a = b
  · subst b
    simp only [ite_true,real_inner_self_eq_norm_sq]
    exact (hu a (fun x => ‖f x - avg f‖^2)).trans_le (spread f hf)
  rw [ite_eq_right hab]
  exact (off f _ _ (hi _ _ hab)).le

end
end Multiplicity.Draw

