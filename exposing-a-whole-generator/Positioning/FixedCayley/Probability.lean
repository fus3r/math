import Positioning.FixedCayley.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Uniform finite expectations and the filter of events with probability tending to one
along the primes. The fibre over a prime can vary with the prime. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

section Average
variable {X Y : Type} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

open scoped Classical in
def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem ind_of_true {P : Prop} (hp : P) : ind P = 1 := ite_eq_left hp
@[simp] theorem ind_of_false {P : Prop} (hp : ¬P) : ind P = 0 := ite_eq_right hp
theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> simp
theorem ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> simp
theorem ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hp : P
  · rw [ind_of_true hp, ind_of_true (h hp)]
  · rw [ind_of_false hp]; exact ind_nonneg _

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)

theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  have h : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

theorem avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_mul (c : ℝ) (f : X → ℝ) : avg (fun x => c * f x) = c * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_sum {I : Type} (s : Finset I) (f : X → I → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x => f x i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_equiv (e : X ≃ Y) (f : X → ℝ) (g : Y → ℝ) (h : ∀ x, f x = g (e x)) :
    avg f = avg g := by
  rw [avg, avg, Fintype.sum_equiv e f g h, Fintype.card_congr e]

theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div,
    div_mul_eq_div_div]
  exact div_right_comm _ _ _

theorem fraction_avg (P : X → Prop) : fraction P = avg (fun x => ind (P x)) := by
  classical
  simp only [fraction, avg, ind, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_zero, Nat.cast_one]

theorem fraction_mono {P Q : X → Prop} (h : ∀ x, P x → Q x) : fraction P ≤ fraction Q := by
  rw [fraction_avg, fraction_avg]
  exact avg_mono fun x => ind_mono (h x)

theorem fraction_one [Nonempty X] (P : X → Prop) (h : ∀ x, P x) : fraction P = 1 := by
  simp only [fraction_avg, ind_of_true (h _), avg_const]

theorem fraction_nonneg (P : X → Prop) : 0 ≤ fraction P := by
  rw [fraction_avg]
  exact avg_nonneg fun x => ind_nonneg _

theorem fraction_le_one [Nonempty X] (P : X → Prop) : fraction P ≤ 1 := by
  rw [fraction_avg, ← avg_const (X := X) 1]
  exact avg_mono fun _ => ind_le_one _

theorem fraction_compl [Nonempty X] (P : X → Prop) :
    fraction P + fraction (fun x => ¬P x) = 1 := by
  rw [fraction_avg, fraction_avg, ← avg_add, ← avg_const (X := X) 1]
  congr 1
  funext x
  by_cases hx : P x <;> simp [hx]

theorem fraction_union (P Q : X → Prop) :
    fraction (fun x => P x ∨ Q x) ≤ fraction P + fraction Q := by
  rw [fraction_avg, fraction_avg, fraction_avg, ← avg_add]
  apply avg_mono
  intro x
  by_cases hp : P x
  · simp [hp, ind_nonneg]
  · simp [hp]

theorem fraction_inter [Nonempty X] (P Q : X → Prop) :
    fraction P + fraction Q - 1 ≤ fraction (fun x => P x ∧ Q x) := by
  have h := fraction_union (fun x => ¬P x) (fun x => ¬Q x)
  have hc := fraction_compl (fun x => P x ∧ Q x)
  simp only [not_and_or] at hc
  linarith [fraction_compl P, fraction_compl Q]

theorem fraction_equiv (e : X ≃ Y) (P : X → Prop) (Q : Y → Prop)
    (h : ∀ x, P x ↔ Q (e x)) : fraction P = fraction Q := by
  rw [fraction_avg, fraction_avg]
  exact avg_equiv e _ _ fun x => congrArg ind (propext (h x))

theorem fraction_fst [Nonempty Y] (P : X → Prop) :
    fraction (fun t : X × Y => P t.1) = fraction P := by
  simp only [fraction_avg, avg_prod, avg_const]

end Average

abbrev Prime := Nat.Primes
abbrev size (p : Prime) : ℝ := (p : ℕ)

theorem grow : Tendsto size growingPrimes atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_comap (f := fun p : Prime => (p : ℕ)))

theorem size_gt_one (p : Prime) : 1 < size p := by
  exact_mod_cast p.property.one_lt

theorem size_pos (p : Prime) : 0 < size p := zero_lt_one.trans (size_gt_one p)

section Events
variable (Ω : Prime → Type) [∀ p, Fintype (Ω p)] [∀ p, Nonempty (Ω p)]

def hp : Filter (Sigma Ω) where
  sets := {E | Tendsto (fun p => fraction fun x : Ω p => (⟨p,x⟩ : Sigma Ω) ∈ E)
    growingPrimes (𝓝 1)}
  univ_sets := by
    change Tendsto _ _ _
    simp only [fraction_one _ (fun _ => Set.mem_univ _)]
    exact tendsto_const_nhds
  sets_of_superset := by
    intro E F h he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
      (fun p => fraction_mono fun x hx => he hx) (fun p => fraction_le_one _)
  inter_sets := by
    intro E F hE hF
    change Tendsto _ _ _ at hE hF
    have hh := (hE.add hF).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rw [add_sub_cancel_right] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun p => fraction_inter _ _) (fun p => fraction_le_one _)

variable {Ω}
theorem hp_iff {P : Sigma Ω → Prop} :
    (∀ᶠ t in hp Ω, P t) ↔
      Tendsto (fun p => fraction (fun x : Ω p => P ⟨p,x⟩)) growingPrimes (𝓝 1) := Iff.rfl

theorem hp_iff_failure {P : Sigma Ω → Prop} :
    (∀ᶠ t in hp Ω, P t) ↔
      Tendsto (fun p => fraction (fun x : Ω p => ¬P ⟨p,x⟩)) growingPrimes (𝓝 0) := by
  rw [hp_iff]
  constructor
  · intro h
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_self] at hh
    exact hh.congr (fun p => sub_eq_of_eq_add
      ((fraction_compl (fun x : Ω p => P ⟨p,x⟩)).symm.trans (add_comm _ _)))
  · intro h
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at hh
    exact hh.congr (fun p =>
      sub_eq_of_eq_add (fraction_compl (fun x : Ω p => P ⟨p,x⟩)).symm)

theorem hp_prime {P : Prime → Prop} (h : ∀ᶠ p in growingPrimes, P p) :
    ∀ᶠ t in hp Ω, P t.1 := by
  rw [hp_iff]
  exact tendsto_const_nhds.congr' (h.mono fun p hp' => (fraction_one _ fun _ => hp').symm)

instance hp_neBot : (hp Ω).NeBot := by
  have := prime_filter_nonempty
  refine ⟨fun h => ?_⟩
  have hh : ∀ᶠ _ in hp Ω, False := by rw [h]; simp
  have ht := hp_iff_failure.mp hh
  have h1 : Tendsto (fun _ : Prime => (1 : ℝ)) growingPrimes (𝓝 0) :=
    ht.congr (fun p => fraction_one _ fun _ => id)
  exact zero_ne_one (tendsto_nhds_unique h1 tendsto_const_nhds)

end Events

abbrev draws (k : ℕ) := hp (fun p => Sample p k)

end
end FixedCayley
