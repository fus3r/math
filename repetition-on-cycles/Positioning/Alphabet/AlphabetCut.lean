import Positioning.Words.Deduction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.FieldTheory.Separable

/-!
Sensitivity of the private comparison estimate to excluding labels.
The paper requires distinct roots of the characteristic polynomial.
The project uses the larger Krylov alphabet. Both tests here act on
the same ambient regular representation. No counting input is assumed
in the finite estimate.
-/

namespace MultiplicityAudit.AlphabetCut
open Finset Cayley Multiplicity.Words.Construction
open scoped BigOperators
noncomputable section

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

private theorem mean_abs {J : Type*} [Fintype J] (g : J → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (hg : ∀ i, |g i| ≤ A) : |𝔼 i, g i| ≤ A := by
  cases isEmpty_or_nonempty J with
  | inl he => simpa [Fintype.expect_eq_sum_div_card] using hA
  | inr hn =>
    exact abs_le.mpr ⟨le_expect univ_nonempty fun i _ => (abs_le.mp (hg i)).1,
       expect_le univ_nonempty fun i _ => (abs_le.mp (hg i)).2⟩

private theorem centered_sum {J : Type*} [Fintype J] (g : J → ℝ) :
    ∑ i, (g i - 𝔼 j, g j) = 0 := by
  cases isEmpty_or_nonempty J with
  | inl he => exact Fintype.sum_empty _
  | inr hn =>
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
        Fintype.expect_eq_sum_div_card, mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero),
        sub_self]

/-- Probability that a uniform label fails the predicate. -/
def loss (p : I → Prop) [DecidablePred p] : ℝ :=
  (Fintype.card {i // ¬ p i} : ℝ) / Fintype.card I

theorem restrict_mean [Nonempty I] (p : I → Prop) [DecidablePred p]
    (g : I → ℝ) {A : ℝ} (hA : 0 ≤ A) (hg : ∀ i, |g i| ≤ A) :
    |(𝔼 i, g i) - 𝔼 i : {i // p i}, g i.val| ≤ loss p * (2*A) := by
  let c := 𝔼 i : {i // p i}, g i.val
  have hc : |c| ≤ A := mean_abs (fun i : {i // p i} => g i.val) hA fun i => hg i.val
  have hdecomp : (𝔼 i, g i) - c =
      (∑ i : {i // ¬ p i}, (g i.val - c)) / (Fintype.card I : ℝ) := by
    have hh := Fintype.sum_subtype_add_sum_subtype p (fun i => g i - c)
    have hz : (∑ i : {i // p i}, (g i.val - c)) = 0 :=
      centered_sum (fun i : {i // p i} => g i.val)
    rw [hz, zero_add] at hh
    rw [hh, ← Fintype.expect_eq_sum_div_card, expect_sub_distrib, Fintype.expect_const]
  change |(𝔼 i, g i) - c| ≤ _
  rw [hdecomp, abs_div, abs_of_nonneg (a := (Fintype.card I : ℝ)) (by positivity), loss, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [card_univ, nsmul_eq_mul] using
    (sum_le_card_nsmul univ (fun i : {i // ¬ p i} => |g i.val - c|) (2*A)
      fun i _ => (abs_sub _ _).trans ((add_le_add (hg i.val) hc).trans (two_mul A).symm.le))

private theorem shift_abs (f : G → ℝ) (s : G) :
    |𝔼 x, f x * f (x * s)| ≤ pair f f := by
  have he : pair (fun x => f (x*s)) (fun x => f (x*s)) = pair f f :=
    mean_perm (Equiv.mulRight s) (fun x => f x * f x)
  have h := pair_sq f (fun x => f (x*s))
  rw [he, ← sq] at h
  exact abs_le_of_sq_le_sq h (pair_nonneg f)

private theorem label_abs {J : Type*} [Fintype J]
    (f : G → ℝ) (s : G) (ι : J → G) :
    |𝔼 x, f x * (f (x * s) - 𝔼 j, f (x * ι j * s))| ≤ 2 * pair f f := by
  simp only [mul_sub, mul_expect, expect_sub_distrib]
  rw [expect_comm]
  apply (abs_sub _ _).trans
  rw [two_mul]
  refine add_le_add (shift_abs f s) (mean_abs _ (pair_nonneg f) ?_)
  intro j
  simpa only [mul_assoc] using shift_abs f (ι j*s)

variable {D : I → Type*} [∀ i, Fintype (D i)]

theorem defect_change [Nonempty I] (p : I → Prop) [DecidablePred p]
    (s : I → G) (ι : ∀ i, D i → G) (f : G → ℝ) :
    |defect s ι f -
      defect (D := fun i : {i // p i} => D i.val) (fun i => s i.val)
        (fun i => ι i.val) f| ≤ 4 * loss p * pair f f := by
  have h := restrict_mean p
    (fun i => 𝔼 x, f x * (f (x * s i) - 𝔼 d, f (x * ι i d * s i)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pair_nonneg f))
    (fun i => label_abs f (s i) (ι i))
  refine h.trans ?_
  exact le_of_eq (by ring)


/-- With the regular action fixed, adding or deleting labels costs at most
four times their relative mass in the full alphabet. -/
theorem transfer [Nonempty I] (p : I → Prop) [DecidablePred p]
    (s : I → G) (ι : ∀ i, D i → G) {δ ε : ℝ} (h : δ + 4 * loss p ≤ ε) :
    (RegularBound s ι δ →
      RegularBound (D := fun i : {i // p i} => D i.val) (fun i => s i.val)
        (fun i => ι i.val) ε) ∧
    (RegularBound (D := fun i : {i // p i} => D i.val) (fun i => s i.val)
        (fun i => ι i.val) δ → RegularBound s ι ε) := by
  constructor
  · intro hb f
    have hc := defect_change p s ι f
    rw [abs_sub_comm] at hc
    have hh := mul_le_mul_of_nonneg_right h (pair_nonneg f)
    have hh' := hb f
    have htriangle := abs_sub_le
      (defect (D := fun i : {i // p i} => D i.val) (fun i => s i.val) (fun i => ι i.val) f)
      (defect s ι f) 0
    simp only [sub_zero] at htriangle
    nlinarith
  · intro hb f
    have hc := defect_change p s ι f
    have hh := mul_le_mul_of_nonneg_right h (pair_nonneg f)
    have hh' := hb f
    have htriangle := abs_sub_le (defect s ι f)
      (defect (D := fun i : {i // p i} => D i.val) (fun i => s i.val) (fun i => ι i.val) f) 0
    simp only [sub_zero] at htriangle
    nlinarith

open scoped Classical

variable (M n p : ℕ) [Fact p.Prime]

def distinct (i : Label n p) : Prop :=
  (i.1.val.2.2 * i.1.val.2.1⁻¹).charpoly.Separable

def removed : ℝ := loss (distinct n p)

def CutBound (δ : ℝ) : Prop :=
  RegularBound (D := fun i : {i // distinct n p i} => H M n p i.val)
    (fun i => generator M n p i.val)
    (fun i => Cayley.inc (coreAction M n p) (H M n p i.val)) δ

theorem finite_comparison (hn : n ≤ p) {δ ε : ℝ} (h : δ + 4 * removed n p ≤ ε) :
    (Bound M n p δ → CutBound M n p ε) ∧ (CutBound M n p δ → Bound M n p ε) := by
  let _ : Nonempty (Alphabet n p) := alphabet_nonempty n p hn
  exact transfer (distinct n p) (generator M n p)
    (D := fun i => H M n p i)
    (fun i => Cayley.inc (coreAction M n p) (H M n p i)) h

/-- The extra labels have asymptotically zero density at every fixed
positive rank divisible by six. This is a separate counting input here. -/
def Negligible : Prop :=
  ∀ n : ℕ, 0 < n → 6 ∣ n → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
    ∀ p ≥ P, ∀ [Fact p.Prime], removed n p ≤ ε

/-- The project's quantifiers, with the distinct-spectrum cut applied only
to the choice of a uniform label. -/
def CutVanishing (M : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, 0 < n ∧ 6 ∣ n ∧ ∃ P : ℕ,
    ∀ p ≥ P, ∀ [Fact p.Prime], CutBound M n p δ

theorem vanishing_iff (h : Negligible) : Vanishing M ↔ CutVanishing M := by
  constructor
  · intro hv δ hδ
    obtain ⟨n, hn, hs, P, hP⟩ := hv (δ/2) (by positivity)
    obtain ⟨Q, hQ⟩ := h n hn hs (δ/8) (by positivity)
    refine ⟨n,hn,hs,P+Q+n,?_⟩
    intro p hp inst
    have hc := hQ p (by omega)
    exact (finite_comparison M n p (by omega) (δ := δ/2) (ε := δ) (by linarith)).1
      (hP p (by omega))
  · intro hv δ hδ
    obtain ⟨n, hn, hs, P, hP⟩ := hv (δ/2) (by positivity)
    obtain ⟨Q, hQ⟩ := h n hn hs (δ/8) (by positivity)
    refine ⟨n,hn,hs,P+Q+n,?_⟩
    intro p hp inst
    have hc := hQ p (by omega)
    exact (finite_comparison M n p (by omega) (δ := δ/2) (ε := δ) (by linarith)).2
      (hP p (by omega))

end
end MultiplicityAudit.AlphabetCut
