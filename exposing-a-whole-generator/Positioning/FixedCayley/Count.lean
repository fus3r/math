import Positioning.FixedCayley.Edge

/-! Variational spectral counts on finite-dimensional complex Hilbert spaces.
Strict inequality in the positive subspace gives a closed upper bound
when the count vanishes. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
open scoped InnerProductSpace

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {A : Op E} {B : Op F} {a b : ℝ} {S : Submodule ℂ E}

@[simp] theorem form_at_zero (A : Op E) : form A 0 = 0 := by
  simp [form, ContinuousLinearMap.reApplyInnerSelf_apply]

@[simp] theorem form_zero (x : E) : form (0 : Op E) x = 0 := by
  simp [form, ContinuousLinearMap.reApplyInnerSelf_apply]

@[simp] theorem form_one (x : E) : form (1 : Op E) x = ‖x‖^2 := by
  rw [form, ContinuousLinearMap.reApplyInnerSelf_apply]; exact inner_self_eq_norm_sq _

@[simp] theorem form_add (A B : Op E) (x : E) :
    form (A+B) x = form A x + form B x := by
  simp only [form, ContinuousLinearMap.reApplyInnerSelf_apply, add_apply, inner_add_left, map_add]

@[simp] theorem form_sub (A B : Op E) (x : E) :
    form (A-B) x = form A x - form B x := by
  simp only [sub_eq_add_neg, form_add, form_neg]

theorem form_vector_smul (A : Op E) (c : ℂ) (x : E) :
    form A (c • x) = ‖c‖ ^ 2 * form A x := A.reApplyInnerSelf_smul x

def Above (A : Op E) (a : ℝ) (S : Submodule ℂ E) : Prop :=
  ∀ x ∈ S, x ≠ 0 → a * ‖x‖ ^ 2 < form A x

def dimsAbove (A : Op E) (a : ℝ) : Set ℕ :=
  {n | ∃ S : Submodule ℂ E, Above A a S ∧ finrank ℂ S = n}

def countAbove (A : Op E) (a : ℝ) : ℕ := sSup (dimsAbove A a)

theorem above_anti (h : a ≤ b) (hs : Above A b S) : Above A a S :=
  fun x hx hn => lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hs x hx hn)

theorem above_span {x : E} (h : a * ‖x‖ ^ 2 < form A x) :
    Above A a (Submodule.span ℂ {x}) := by
  intro y hy hn
  obtain ⟨z,rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hz : z ≠ 0 := fun he => hn (by rw [he,zero_smul])
  rw [form_vector_smul, norm_smul, mul_pow, mul_left_comm]
  exact mul_lt_mul_of_pos_left h (by positivity)

theorem countAbove_le {d : ℕ} (h : ∀ S : Submodule ℂ E, Above A a S → finrank ℂ S ≤ d) :
    countAbove A a ≤ d :=
  csSup_le' fun _ ⟨S,hs,he⟩ => he ▸ h S hs

variable [FiniteDimensional ℂ E]

theorem dimsAbove_bdd (A : Op E) (a : ℝ) : BddAbove (dimsAbove A a) :=
  ⟨finrank ℂ E, fun _ ⟨S,_,he⟩ => he ▸ S.finrank_le⟩

theorem above_dim (h : Above A a S) : finrank ℂ S ≤ countAbove A a :=
  le_csSup (dimsAbove_bdd A a) ⟨S,h,rfl⟩

theorem countAbove_attained (A : Op E) (a : ℝ) :
    ∃ S : Submodule ℂ E, Above A a S ∧ finrank ℂ S = countAbove A a := by
  have h : Above A a ⊥ := by simp [Above]
  exact Nat.sSup_mem (s := dimsAbove A a) ⟨_,⊥,h,rfl⟩ (dimsAbove_bdd A a)

theorem countAbove_anti (A : Op E) : Antitone (countAbove A) :=
  fun _ _ h => countAbove_le fun _ hs => above_dim (above_anti h hs)

theorem countAbove_zero : countAbove A a = 0 ↔ Upper A a := by
  constructor
  · intro h x
    by_contra! hlt
    have hs := above_dim (above_span hlt)
    rw [h, Nat.le_zero, Submodule.finrank_eq_zero] at hs
    have hx := Submodule.mem_span_singleton_self (R := ℂ) x
    rw [hs, Submodule.mem_bot] at hx
    simp [hx] at hlt
  · intro h
    apply Nat.eq_zero_of_le_zero
    apply countAbove_le
    intro S hS
    rw [Nat.le_zero, Submodule.finrank_eq_zero]
    by_contra hne
    obtain ⟨x,hx,h0⟩ := S.ne_bot_iff.mp hne
    exact (h x).not_gt (hS x hx h0)

theorem countAbove_mono {A' : Op E}
    (h : ∀ x, a * ‖x‖ ^ 2 < form A x → b * ‖x‖ ^ 2 < form A' x) :
    countAbove A a ≤ countAbove A' b :=
  countAbove_le fun _ hs => above_dim fun x hx hn => h x (hs x hx hn)

theorem cut_dim (S T : Submodule ℂ E) :
    finrank ℂ S ≤ finrank ℂ (S ⊓ Tᗮ : Submodule ℂ E) + finrank ℂ T := by
  have h := S.finrank_sup_add_finrank_inf_eq Tᗮ
  have h₁ := (S ⊔ Tᗮ : Submodule ℂ E).finrank_le
  have h₂ := T.finrank_add_finrank_orthogonal
  omega

theorem dim_of_disjoint {S T : Submodule ℂ E} (hd : Disjoint S Tᗮ) :
    finrank ℂ S ≤ finrank ℂ T := by
  have h := cut_dim S T
  rwa [hd.eq_bot, Submodule.finrank_eq_zero.mpr rfl, zero_add] at h

variable [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ E] in
theorem map_above_dim (L : E →ₗ[ℂ] F)
    (h : ∀ x ∈ S, x ≠ 0 → b * ‖L x‖ ^ 2 < form B (L x)) :
    finrank ℂ S ≤ countAbove B b := by
  let f := L.comp S.subtype
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    have hL : L x.val = 0 := hx
    apply (Submodule.mem_bot ℂ).mpr
    apply Subtype.ext
    by_contra hn
    have hh := h _ x.property hn
    simp [hL] at hh
  rw [← LinearMap.finrank_range_of_inj hf]
  apply above_dim
  rintro _ ⟨x,rfl⟩ hx
  exact h _ x.property (fun he => hx (by change L (S.subtype x) = 0; rw [he,map_zero]))

/-- After discarding T, the image of every strictly positive direction
is still strictly positive in the comparison operator. -/
theorem countAbove_compare (L : E →ₗ[ℂ] F) (T : Submodule ℂ E)
    (h : ∀ x ∈ Tᗮ, a * ‖x‖ ^ 2 < form A x → b * ‖L x‖ ^ 2 < form B (L x)) :
    countAbove A a ≤ countAbove B b + finrank ℂ T := by
  apply countAbove_le
  intro S hs
  refine (cut_dim S T).trans (Nat.add_le_add_right ?_ _)
  exact map_above_dim L fun x hx hn => h x hx.2 (hs x hx.1 hn)

omit [FiniteDimensional ℂ E] in
theorem countAbove_map (L : E →ₗ[ℂ] F)
    (h : ∀ x, a * ‖x‖ ^ 2 < form A x → b * ‖L x‖ ^ 2 < form B (L x)) :
    countAbove A a ≤ countAbove B b :=
  countAbove_le fun _ hs => map_above_dim L fun x hx hn => h x (hs x hx hn)

end
end FixedCayley
