import Positioning.FixedCayley.Draws

/-! Scale the walk so the critical free Green function is one. Equivalently,
multiply both sides of (path) by the paper's t. A single term is
u (U + U*) with u = √(2k−1)/(2k−2), and the scalar increment is 1/(k−1).
This keeps the exact tree edge, including the first correction. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Real

def light (k : ℕ) : ℝ := √(2 * (k : ℝ) - 1) / (2 * (k - (1:ℝ)))
def step (k : ℕ) : ℝ := 1 / ((k : ℝ) - 1)
def barrier (k j : ℕ) : ℝ := 1 + j * step k
def width (k : ℕ) : ℝ := (k : ℝ) ^ ((-1 : ℝ) - 1/3200)
def allowance (k : ℕ) : ℝ := (k : ℝ) ^ ((-1 : ℝ) - 1/4000)

variable {k : ℕ}

theorem cast_two (hk : 2 ≤ k) : 2 ≤ (k : ℝ) := by exact_mod_cast hk
theorem cast_large (hk : 2 ≤ k) : 1 < (k : ℝ) := by linarith [cast_two hk]

theorem light_pos (hk : 2 ≤ k) : 0 < light k := by
  have h := cast_two hk
  unfold light
  exact div_pos (sqrt_pos_of_pos (by linarith)) (by linarith)

theorem step_pos (hk : 2 ≤ k) : 0 < step k :=
  one_div_pos.mpr (sub_pos.mpr (cast_large hk))

theorem barrier_succ (k j : ℕ) : barrier k (j+1) = barrier k j + step k := by
  rw [barrier, barrier, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_assoc]

theorem barrier_ge_one (hk : 2 ≤ k) (j : ℕ) : 1 ≤ barrier k j :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (step_pos hk).le)

theorem barrier_le_three (hk : 2 ≤ k) {j : ℕ} (hj : j ≤ k) : barrier k j ≤ 3 := by
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  rw [barrier, step, ← mul_div_assoc, mul_one, add_comm, ← le_sub_iff_add_le,
    div_le_iff₀ (sub_pos.mpr (cast_large hk))]
  linarith [cast_two hk]

theorem step_eq (hk : 2 ≤ k) : step k = √(1 + 4 * light k ^ 2) - 1 := by
  have hk' := cast_two hk
  have hn := sub_pos.mpr (cast_large hk)
  have he : 1 + 4 * light k ^ 2 = (step k + 1) ^ 2 := by
    rw [light, div_pow, sq_sqrt (by linarith), step]
    field_simp
    ring
  rw [he, sqrt_sq (by have := step_pos hk; positivity), add_sub_cancel_right]

theorem tree_edge (hk : 2 ≤ k) :
    barrier k k = light k * (2 * √(2 * (k : ℝ) - 1)) := by
  have hn := sub_pos.mpr (cast_large hk)
  rw [barrier, step, light]
  field_simp
  rw [sq_sqrt (by linarith)]
  ring

theorem width_pos (hk : 2 ≤ k) : 0 < width k :=
  Real.rpow_pos_of_pos (by linarith [cast_two hk]) _

theorem light_lower (hk : 2 ≤ k) : (1:ℝ) ≤ light k * 2 * √(k : ℝ) := by
  have hk' := cast_two hk
  have hn := sub_pos.mpr (cast_large hk)
  have h : √(k : ℝ) ≤ √(2 * (k : ℝ) - 1) := sqrt_le_sqrt (by linarith)
  unfold light
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right h (sqrt_nonneg (k : ℝ)), sq_sqrt (Nat.cast_nonneg k)]

/-- Conversion from the scaled error, with the absolute choice C = 2. -/
theorem edge_scale (hk : 2 ≤ k) :
    barrier k k + allowance k ≤ light k * edge 2 k := by
  have hp : 0 < (k : ℝ) := by linarith [cast_two hk]
  have he : (k : ℝ) ^ (-(1/2 : ℝ) - 1/4000) = √(k : ℝ) * allowance k := by
    rw [allowance, sqrt_eq_rpow, ← Real.rpow_add hp]
    congr 1
    norm_num
  rw [tree_edge hk, edge, he, mul_add, add_le_add_iff_left, ← mul_assoc, ← mul_assoc]
  exact le_mul_of_one_le_left (Real.rpow_nonneg hp.le _) (light_lower hk)

theorem width_budget :
    ∀ᶠ k : ℕ in atTop, width k * (k : ℝ) ^ (1/16000 : ℝ) = allowance k := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  rw [width, allowance, ← Real.rpow_add (by linarith [cast_two hk])]
  congr 1
  norm_num

section Operator
open scoped InnerProductSpace
variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E
def form (A : Op E) (x : E) : ℝ := A.reApplyInnerSelf x
def Upper (A : Op E) (t : ℝ) : Prop := ∀ x, form A x ≤ t * ‖x‖ ^ 2

@[simp] theorem form_smul (a : ℝ) (A : Op E) (x : E) : form (a • A) x = a * form A x := by
  rw [form, form, ContinuousLinearMap.reApplyInnerSelf_apply,
    ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply,
    ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]
  exact Complex.re_ofReal_mul _ _

@[simp] theorem form_neg (A : Op E) (x : E) : form (-A) x = -form A x := by
  simp only [form, ContinuousLinearMap.reApplyInnerSelf_apply, neg_apply,
    inner_neg_left, map_neg]

theorem Upper.mono {A : Op E} {s t : ℝ} (h : Upper A s) (hst : s ≤ t) : Upper A t :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hst (sq_nonneg _))

theorem rayleigh_le {A : Op E} {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (h : Upper (c • A) (c * b)) (x : E) : A.rayleighQuotient x ≤ b := by
  by_cases hx : x = 0
  · simp [hx, ContinuousLinearMap.rayleighQuotient, hb]
  change form A x / ‖x‖ ^ 2 ≤ b
  rw [div_le_iff₀ (by positivity)]
  have hh := h x
  rw [form_smul, mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ hc).mp hh

variable [FiniteDimensional ℂ E]

def SignedGood (g : Fin k → G) (a b : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V), ρ.IsIrreducible → ¬ρ.IsTrivial → Unitary ρ →
      Upper (a • adjacency ρ g) b

theorem both_edges (hk : 2 ≤ k) {g : Fin k → G}
    (hplus : SignedGood g (light k) (barrier k k + allowance k))
    (hminus : SignedGood g (-light k) (barrier k k + allowance k)) : Good g (edge 2 k) := by
  rw [good_iff]
  rintro ⟨V, h1, h2, h3, ρ, hi, hn, hu, x, hx⟩
  have hb : 0 ≤ edge 2 k := by unfold edge; positivity
  rcases hx with hx | hx
  · exact (not_lt.mpr (rayleigh_le (light_pos hk) hb
      ((hplus V ρ hi hn hu).mono (edge_scale hk)) x)) hx
  · have hh := (hminus V ρ hi hn hu).mono (edge_scale hk)
    rw [neg_smul, ← smul_neg] at hh
    have hl := rayleigh_le (light_pos hk) hb hh x
    change form (-(adjacency ρ g)) x / ‖x‖ ^ 2 ≤ _ at hl
    rw [form_neg, neg_div, neg_le] at hl
    exact not_lt.mpr hl hx

end Operator

def OneSide (k : ℕ) (a : ℝ) : Prop :=
  ∀ᶠ t in draws k, SignedGood t.2 a (barrier k k + allowance k)

theorem fixed_of_sides (hs : ∀ᶠ k : ℕ in atTop, ∀ a : ℝ, |a| = light k → OneSide k a) :
    FixedAudit.Target := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.mp ((eventually_ge_atTop (2:ℕ)).and hs)
  refine ⟨2, by norm_num, k₀, (h₀ k₀ le_rfl).1, fun k hk => ?_⟩
  obtain ⟨hk',h⟩ := h₀ k hk
  have h₁ := h _ (abs_of_pos (light_pos hk'))
  have h₂ := h _ (abs_of_neg (neg_neg_of_pos (light_pos hk')) |>.trans (neg_neg _))
  change Tendsto (fun p => fraction fun g : Sample p k => Good g (edge 2 k)) _ _
  refine (hp_iff (Ω := fun p => Sample p k) (P := fun t => Good t.2 (edge 2 k))).mp ?_
  exact (h₁.and h₂).mono fun _ ht => both_edges hk' ht.1 ht.2

end
end FixedCayley
