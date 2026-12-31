import Positioning.Deletion.Control
import Positioning.Selection.Mixing

/-! Every translate of a scalar expander gives a controlled
sample. Averaging over a common translate restores the uniform law,
even when both weights and projections depend on that translate. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]

variable {A : Type} [Fintype A] [Nonempty A] {s : I → G} {r ε η : ℝ}

theorem translations (s : I → G) (f : G → ℝ) :
    (𝔼 b, f b) = 𝔼 g, 𝔼 i, f (g * s i) := by
  have he (i) : (𝔼 g, f (g * s i)) = 𝔼 b, f b := Cayley.mean_perm (Equiv.mulRight _) _
  rw [expect_comm]
  simp only [he,Fintype.expect_const]

variable [FiniteDimensional ℝ E] (π : Rep V E) (D : A × G → Subgroup V) (ρ : Rep G E)
    (he : 0 ≤ η) (h : ∀ i, Commutes π (D i) ρ) (hc : ∀ i j, Near π (D i) (D j) η)
    (hr : Small G r) (hm : Selection.Both s ε) (hε : 0 ≤ ε)

include he h hc hr hm hε

theorem translate (w : A × G → ℝ) (hw : ∀ i, |w i| ≤ 1) (x : E) :
    |𝔼 i, w i * fluctuation π (D i) ρ x i.2| ≤ error ε r η (Fintype.card I) * ‖x‖^2 := by
  rw [Cayley.mean_prod]
  apply expect_abs
  intro a
  rw [translations s]
  apply expect_abs
  intro g
  let t (i : I) := (a,g*s i)
  exact control π (D ∘ t) ρ (fun i => g*s i) he (fun i => h (t i)) (fun i j => hc (t i) (t j))
    hr (hm.translate g true) hε (w ∘ t) (fun i => hw (t i)) x

theorem lower (w : A × G → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (x : E) :
    -(error ε r η (Fintype.card I)) * ‖x‖^2 ≤ 𝔼 i, w i * value π (D i) ρ x i.2 := by
  rw [neg_mul]
  refine (abs_le.mp (translate π D ρ he h hc hr hm hε w
    (fun i => (abs_of_nonneg (hw i)).trans_le (hw' i)) x)).1.trans ?_
  refine expect_le_expect fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  exact sub_le_self _ (positive π _ ρ x (h i))

end
end Multiplicity.Deletion

