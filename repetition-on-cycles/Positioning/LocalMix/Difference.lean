import Positioning.LocalMix.Bias

/-! Character sums for the law of an independent difference. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable [Fintype G] [Fintype I] [Nonempty I] {s : I → G} {ε : ℝ}

def diff (s : I → G) (z : I × I) := (s z.1)⁻¹ * s z.2

omit [Fintype G] [Fintype I] [Nonempty I] in
theorem additive_inv {A : Type*} [AddGroup A] {χ : G → A}
    (h : ∀ a b, χ (a*b) = χ a + χ b) (g : G) : χ g⁻¹ = -χ g := by
  have he : χ 1 = 0 := by simpa using h 1 1
  exact eq_neg_of_add_eq_zero_left (by rw [← h,inv_mul_cancel,he])

theorem char_zero {χ : G → ZMod p} (h : ∀ a b, χ (a*b) = χ a + χ b)
    {g : G} (hg : χ g ≠ 0) : (𝔼 x, stdAddChar (χ x)) = 0 := by
  have he : (𝔼 x, stdAddChar (χ (g*x))) = 𝔼 x, stdAddChar (χ x) :=
    Fintype.expect_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  simp only [h,map_add_eq_mul,← mul_expect] at he
  by_contra hn
  apply injective_stdAddChar.ne hg
  rw [map_zero_eq_one]
  exact mul_right_cancel₀ hn (he.trans (one_mul _).symm)

omit [Nonempty I] in
theorem avg_conj (f : I → ℂ) : (𝔼 i, conj (f i)) = conj (𝔼 i, f i) := by
  simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

theorem Bias.diff (h : Bias p s ε) : Bias p (diff s) (ε^2) := by
  intro χ hχ
  by_cases ht : ∀ g, χ g = 0
  · simp only [ht,Fintype.expect_const,sub_self,norm_zero,sq_nonneg]
  push Not at ht
  obtain ⟨g,hg⟩ := ht
  have he := h χ hχ
  rw [char_zero hχ hg,sub_zero] at he ⊢
  rw [← univ_product_univ,expect_product]
  simp only [LocalMix.diff,hχ,additive_inv hχ,map_add_eq_mul,map_neg_eq_conj,
    ← mul_expect,← expect_mul,avg_conj,norm_mul,Complex.norm_conj,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) he _

theorem of_nonzero (he : 0 ≤ ε)
    (h : ∀ χ : G → ZMod p, (∀ a b, χ (a*b) = χ a + χ b) →
      (∃ g, χ g ≠ 0) → ‖𝔼 i, stdAddChar (χ (s i))‖ ≤ ε) : Bias p s ε := by
  intro χ hχ
  by_cases ht : ∀ g, χ g = 0
  · simpa only [ht,Fintype.expect_const,sub_self,norm_zero] using he
  push Not at ht
  obtain ⟨g,hg⟩ := ht
  rw [char_zero hχ hg,sub_zero]
  exact h χ hχ ⟨g,hg⟩

end
end Multiplicity.LocalMix
