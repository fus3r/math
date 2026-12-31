import Positioning.Deletion.Translate
import Positioning.Transfer.Uniform

/-! For all large primes at fixed rank, choose one expander of
a fixed size. Its size may depend on the target accuracy. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


variable {E V G I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Group V] [Fintype V] [Group G] [Fintype G] [Fintype I] [Nonempty I]

open Filter Words Selection

omit [Nonempty I] in
theorem map_mix {L : Type} [Group L] [Fintype L] (e : G ≃* L) {s : I → G} {ε : ℝ}
    (h : Mixing s ε) : Mixing (e ∘ s) ε := by
  intro f hf
  have he (u : L → ℝ) : (𝔼 g, u (e g)) = 𝔼 b, u b :=
    Fintype.expect_equiv e.toEquiv _ _ (fun _ => rfl)
  have ht := h (fun g => f (e g)) ((he f).trans hf)
  rw [he (fun b => f b^2)] at ht
  rw [← he (fun g => scalar (e ∘ s) f g ^ 2)]
  simpa only [scalar,map_mul,Function.comp_apply] using ht

omit [Nonempty I] in
theorem map_both {L : Type} [Group L] [Fintype L] (e : G ≃* L) {s : I → G} {ε : ℝ}
    (h : Both s ε) : Both (e ∘ s) ε := by
  refine ⟨map_mix e h.1,?_⟩
  simpa only [Function.comp_def,map_inv] using map_mix e h.2

theorem expander {ε : ℝ} (he : 0 < ε) {n : ℕ} (hn : 0 < n) (h6 : 6 ∣ n) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I), ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      ∃ s : I → Construction.K n p, Both s ε := by
  obtain ⟨t,rfl⟩ := h6
  have : NeZero t := NeZero.of_pos (by omega)
  let e : (Fin 6 × Fin t) ≃ Fin (6*t) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨J,f,u,w,h⟩ := Expansion.Six.expands (Fintype.card_fin 6) ε he
  refine ⟨J,f,u,?_⟩
  filter_upwards [h (Fin t) 1 zero_lt_one] with p hp
  intro _
  obtain ⟨X,hx⟩ : ∃ X : MatPair (Fin t) p, Good w ε X := by
    by_contra! hbad
    have hu := hp
    simp only [Draw.miss,Layers.flag_true (hbad _),Fintype.expect_const,lt_self_iff_false] at hu
  exact ⟨_,map_both (Transfer.core e) hx⟩

end
end Multiplicity.Deletion

