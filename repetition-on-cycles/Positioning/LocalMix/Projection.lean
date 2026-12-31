import Positioning.LocalMix.Product

/-!
The first estimate in multiplicity.tex §3. The subgroups can be
arbitrary subgroups of a common local group of bounded class and
exponent p. This includes conjugated invariant projections.
-/
namespace Multiplicity.LocalMix
open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section

variable {G X I : Type*} [Group G] {p : ℕ} [Fact p.Prime]

open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (π : Rep G E) {d : ℕ} {A B H : Subgroup G}

structure Short (H : Subgroup G) (p d : ℕ) : Prop where
  exponent : ∀ a ∈ H, a^p = 1
  depth : H.lowerCentralSeries (d+1) = ⊥

omit [Fact p.Prime] in
theorem Short.mono (h : Short H p d) (ha : A ≤ H) : Short A p d where
  exponent a hh := h.exponent a (ha hh)
  depth := eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_mono _ ha).trans_eq h.depth)

omit [Fact p.Prime] in
theorem Short.subtype (h : Short H p d) (a : H) : a^p = 1 :=
  Subtype.ext (by rw [Subgroup.coe_pow,h.exponent _ a.property,Subgroup.coe_one])

omit [Fact p.Prime] in
theorem Short.nilpotent (h : Short H p d) :
    (⊤ : Subgroup H).lowerCentralSeries (d+1) = ⊥ := by
  rw [← Subgroup.map_subtype_inj,Subgroup.map_bot,Subgroup.top_subtype_lowerCentralSeries,h.depth]

def proj (A : Subgroup G) [Fintype A] (x : E) := avg fun a : A => π a x

variable [Fintype A] [Fintype B] [Fintype ↥(A ⊔ B)]

omit [Fintype ↥(A ⊔ B)] in
theorem proj_product (v : E) :
    mean (π.comp (A ⊔ B).subtype) (product A B) v = proj π A (proj π B v) := by
  rw [mean,avg_prod]
  apply avg_congr
  intro a
  rw [proj,action_avg]
  exact avg_congr fun b => action π (a:G) (b:G) v

theorem intersection [FiniteDimensional ℝ E] (h : Short H p d)
    (ha : A ≤ H) (hb : B ≤ H) (v : E) :
    ‖proj π A (proj π B v) - proj π (A ⊔ B) v‖ ≤ loss p 0 d * ‖v‖ := by
  have hh := h.mono (sup_le ha hb)
  rw [← proj_product]
  exact operator _ hh.subtype (product_bias _ _ p) hh.nilpotent v

end
end Multiplicity.LocalMix
