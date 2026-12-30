import Positioning.FixedCayley.Blocks

/-! The finite list of tests for each prime is fixed before sampling.
Both directions hold at every tuple and for either real sign. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace
open Module

section General
variable {G E : Type} [Group G] {k : ℕ}

theorem Block.nontrivial (W : Block G) : ¬ W.rep.IsTrivial := by
  intro h
  obtain ⟨x,hx⟩ := exists_ne (0 : W.E)
  exact hx (W.noFixed x fun g => W.rep.isTrivial_apply g x)

variable [Fintype G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ρ : Representation ℂ G E}

theorem sum_inner_coeff (u : Unitary ρ) {I : Type} [Fintype I] (e : OrthonormalBasis I ℂ E)
    (x y : E) :
    ∑ i, RCLike.re ⟪coeff ρ (e i) x,coeff ρ (e i) y⟫_ℂ =
      Fintype.card G * RCLike.re ⟪x,y⟫_ℂ := by
  simp only [← map_sum, PiLp.inner_apply]
  rw [sum_comm]
  change RCLike.re (∑ g : G, ∑ i : I, ⟪⟪e i, ρ g x⟫_ℂ,⟪e i, ρ g y⟫_ℂ⟫_ℂ) = _
  simp only [RCLike.inner_apply', inner_conj_symm, e.sum_inner_mul_inner,
    u _ x y, sum_const, card_univ, map_nsmul]
  rw [nsmul_eq_mul]

variable [FiniteDimensional ℂ E]

theorem signed_of_regular (g : Fin k → G) (a b : ℝ)
    (h : Upper (a • adjacency (E := ↥(zeroSum G).toSubmodule) (zeroSum G).toRepresentation g) b)
    (u : Unitary ρ) (hf : NoFixed ρ) :
    Upper (a • adjacency ρ g) b := by
  intro x
  let e := stdOrthonormalBasis ℂ E
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [form_smul, mul_left_comm, mul_left_comm _ b, ← sum_coeff u e]
  unfold form
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ← sum_inner_coeff u e, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  have he := upper_sub (right_unitary G) (zeroSum G) h
    ((zeroSum_iff G _).mpr (coeff_zeroSum hf (e i) x))
  rw [form_smul] at he
  rw [← coeff_transport u]
  exact he

end General

def family (p : Prime) :=
  Classical.choice (splitting_exists (sub_unitary (right_unitary (SL p)) (zeroSum (SL p)))
    (zeroSum_noFixed (SL p)))

abbrev Index (p : Prime) := (family p).I
abbrev block (p : Prime) (i : Index p) : Block (SL p) := (family p).pieces i

theorem signed_iff_tests {p : Prime} {k : ℕ} (g : Sample p k) (a b : ℝ) :
    SignedGood g a b ↔ ∀ i, (block p i).test g a b := by
  constructor
  · intro h i
    exact h _ _ (block p i).irreducible (block p i).nontrivial (block p i).unitary
  · intro h V _ _ _ ρ hi hn hu
    exact signed_of_regular g a b ((family p).controls g a b h) hu
      (irreducible_noFixed hi hn)

theorem sl_card_le (p : Prime) : Fintype.card (SL p) ≤ (p : ℕ) ^ 4 := by
  let f : SL p → Fin 2 → Fin 2 → ZMod (p:ℕ) := fun A i j => A.val i j
  have hf : Function.Injective f := by
    intro x y he
    exact Matrix.SpecialLinearGroup.ext _ _ fun i j => congrFun (congrFun he i) j
  refine (Fintype.card_le_of_injective f hf).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

theorem family_dim (p : Prime) :
    (finrank ℂ ↥(zeroSum (SL p)).toSubmodule : ℝ) ≤ size p ^ (4 : ℝ) := by
  have h := (zeroSum (SL p)).toSubmodule.finrank_le
  rw [finrank_euclideanSpace] at h
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact_mod_cast h.trans (sl_card_le p)

theorem index_card (p : Prime) : (Fintype.card (Index p) : ℝ) ≤ size p ^ (4 : ℝ) :=
  (Nat.cast_le.mpr (family p).count).trans (family_dim p)

theorem block_dim (p : Prime) (i : Index p) :
    ((block p i).dim : ℝ) ≤ size p ^ (4 : ℝ) :=
  (Nat.cast_le.mpr ((family p).dim i)).trans (family_dim p)

theorem fixed_of_blocks
    (hs : ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, |a| = light k →
      ∀ᶠ t in draws k, ∀ i, (block t.1 i).test t.2 a (barrier k k + allowance k)) :
    FixedAudit.Target := by
  apply fixed_of_sides
  filter_upwards [hs] with k hk a ha
  exact (hk a ha).mono fun t ht => (signed_iff_tests _ _ _).mpr ht

end
end FixedCayley
