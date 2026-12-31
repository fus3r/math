import Positioning.LocalMix.Operator

/-! Exact scalar cancellation on a product of two subgroups. -/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open ZMod AddChar
variable (A B : Subgroup G)

def product (z : A × B) : ↥(A ⊔ B) :=
  Subgroup.inclusion le_sup_left z.1 * Subgroup.inclusion le_sup_right z.2

theorem on_generators {χ : ↥(A ⊔ B) → ZMod p} (h : ∀ a b, χ (a*b) = χ a + χ b)
    (hx : ∃ g, χ g ≠ 0) :
    (∃ a : A, χ (Subgroup.inclusion le_sup_left a) ≠ 0) ∨
    (∃ b : B, χ (Subgroup.inclusion le_sup_right b) ≠ 0) := by
  obtain ⟨g,hg⟩ := hx
  by_contra! hh
  let D : Subgroup ↥(A ⊔ B) :=
    { carrier := {x | χ x = 0}
      one_mem' := by simpa using h 1 1
      mul_mem' := by
        intro a b ha hb
        change χ (a*b) = 0
        rw [h,show χ a = 0 from ha,show χ b = 0 from hb,add_zero]
      inv_mem' := by
        intro a ha
        change χ a⁻¹ = 0
        rw [additive_inv h,show χ a = 0 from ha,neg_zero] }
  have hu : A ⊔ B ≤ D.map (A ⊔ B).subtype :=
    sup_le (fun a ha => ⟨_,hh.1 (⟨a,ha⟩ : A),rfl⟩) (fun b hb => ⟨_,hh.2 (⟨b,hb⟩ : B),rfl⟩)
  obtain ⟨z,hz,he⟩ := hu g.property
  exact hg (by rw [← show z = g from Subtype.ext he]; exact hz)

variable [Fintype A] [Fintype B] [Fintype ↥(A ⊔ B)]

theorem product_bias (p : ℕ) [Fact p.Prime] : Bias p (product A B) 0 := by
  apply of_nonzero le_rfl
  intro χ hχ hx
  let f : A →* ↥(A ⊔ B) := Subgroup.inclusion le_sup_left
  let g : B →* ↥(A ⊔ B) := Subgroup.inclusion le_sup_right
  have he (a : A) (b : B) : stdAddChar (χ (product A B (a,b))) =
      stdAddChar (χ (f a)) * stdAddChar (χ (g b)) := by
    change stdAddChar (χ (f a * g b)) = _
    rw [hχ,map_add_eq_mul]
  rw [← univ_product_univ,expect_product]
  simp only [he,← mul_expect,← expect_mul]
  rcases on_generators A B hχ hx with ⟨a,ha⟩ | ⟨b,hb⟩
  · have hh := char_zero (χ := fun x => χ (f x))
      (fun a b => by rw [map_mul,hχ]) (g := a) ha
    rw [hh,zero_mul,norm_zero]
  · have hh := char_zero (χ := fun x => χ (g x))
      (fun a b => by rw [map_mul,hχ]) (g := b) hb
    rw [hh,mul_zero,norm_zero]

end
end Multiplicity.LocalMix
