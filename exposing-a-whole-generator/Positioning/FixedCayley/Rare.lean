import Positioning.FixedCayley.Draws

/-! A probability estimate per block, restricted to a single event common
to all blocks. The restriction need only have probability tending to one.
The step lemma uses the restriction on the old variables before applying the
conditional bound. A new restriction may then be imposed without conditioning. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {n : ℕ}

def past (t : Draw (n+1)) : Draw n := ⟨t.1, history (Nat.le_succ n) t.2⟩
def extend (t : Draw n) (y : SL t.1) : Draw (n+1) := ⟨t.1, Fin.snoc t.2 y⟩
def lastDraw (t : Draw (n+1)) := t.2 (Fin.last n)

theorem tendsto_past : Tendsto (@past n) (draws (n+1)) (draws n) :=
  tendsto_history (Nat.le_succ n)

theorem past_extend_snd (t : Draw n) (y : SL t.1) : (past (extend t y)).2 = t.2 :=
  history_snoc t.2 y le_rfl

@[simp] theorem past_extend (t : Draw n) (y : SL t.1) : past (extend t y) = t := by
  exact congrArg (Sigma.mk t.1) (past_extend_snd t y)

@[simp] theorem extend_past (t : Draw (n+1)) : extend (past t) (lastDraw t) = t :=
  congrArg (Sigma.mk t.1) (snoc_history t.2)

theorem fraction_snoc (p : Prime) (P : Draw (n+1) → Prop) :
    fraction (fun g : Sample p (n+1) => P ⟨p,g⟩) =
      avg (fun g : Sample p n => fraction (fun y : SL p => P (extend ⟨p,g⟩ y))) := by
  simp only [fraction_avg]
  exact avg_snoc (fun g : Sample p (n+1) => ind (P ⟨p,g⟩))

theorem fraction_exists {X I : Type} [Fintype X] [Fintype I] (P : X → I → Prop)
    {r : ℝ} (h : ∀ i, fraction (fun x => P x i) ≤ r) :
    fraction (fun x => ∃ i, P x i) ≤ Fintype.card I * r := by
  simp only [fraction_avg] at h ⊢
  calc
    _ ≤ avg (fun x => ∑ i, ind (P x i)) := by
      apply avg_mono
      intro x
      by_cases hx : ∃ i, P x i
      · rw [ind_of_true hx]
        obtain ⟨i,hi⟩ := hx
        exact (ind_of_true hi).symm.le.trans
          (single_le_sum (f := fun i => ind (P x i)) (fun _ _ => ind_nonneg _) (mem_univ i))
      · rw [ind_of_false hx]
        exact sum_nonneg fun _ _ => ind_nonneg _
    _ ≤ _ := by
      rw [avg_sum]
      simpa only [card_univ, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun i => avg (fun x => ind (P x i))) r (fun i _ => h i)

abbrev Event (B : Prime → Type) (n : ℕ) := (t : Draw n) → B t.1 → Prop

def Rare {B : Prime → Type} (P : Event B n) (q : Prime → ℝ) : Prop :=
  ∃ S : Draw n → Prop, (∀ᶠ t in draws n, S t) ∧ ∀ᶠ p in growingPrimes, ∀ b : B p,
    fraction (fun g : Sample p n => S ⟨p,g⟩ ∧ P ⟨p,g⟩ b) ≤ q p

def FreshRare {B : Prime → Type} (P : Event B (n+1)) (q : Prime → ℝ) : Prop :=
  ∀ᶠ t in draws n, ∀ b : B t.1, fraction (fun y : SL t.1 => P (extend t y) b) ≤ q t.1

namespace Rare
variable {B : Prime → Type} {P Q : Event B n} {q r : Prime → ℝ}

theorem trivial (P : Event B n) (hq : ∀ p, 1 ≤ q p) : Rare P q :=
  ⟨fun _ => True, Eventually.of_forall fun _ => True.intro,
    Eventually.of_forall fun p _ => (fraction_le_one _).trans (hq p)⟩

theorem of_hp (h : ∀ᶠ t in draws n, ∀ b, ¬ P t b) (hq : ∀ p, 0 ≤ q p) : Rare P q := by
  refine ⟨_, h, Eventually.of_forall fun p b => ?_⟩
  have hn (g : Sample p n) : ¬((∀ b, ¬P ⟨p,g⟩ b) ∧ P ⟨p,g⟩ b) :=
    fun ht => ht.1 b ht.2
  simp only [fraction_avg, ind_of_false (hn _), avg_const, hq p]

theorem mono (h : Rare P q) (he : ∀ᶠ t in draws n, ∀ b, Q t b → P t b)
    (hr : ∀ᶠ p in growingPrimes, q p ≤ r p) : Rare Q r := by
  obtain ⟨S,hS,hp⟩ := h
  refine ⟨_, hS.and he, ?_⟩
  filter_upwards [hp,hr] with p ha hb b
  exact (fraction_mono fun g hg => ⟨hg.1.1, hg.1.2 b hg.2⟩).trans ((ha b).trans hb)

theorem union (h : Rare P q) (h' : Rare Q r) :
    Rare (B := B) (n := n) (fun t b => P t b ∨ Q t b) (fun p => q p + r p) := by
  obtain ⟨S,hS,hp⟩ := h
  obtain ⟨T,hT,ht⟩ := h'
  refine ⟨_, hS.and hT, ?_⟩
  filter_upwards [hp,ht] with p ha hb b
  refine le_trans ?_ ((fraction_union _ _).trans (add_le_add (ha b) (hb b)))
  exact fraction_mono fun g hg =>
    hg.2.imp (fun hv => ⟨hg.1.1,hv⟩) fun hv => ⟨hg.1.2,hv⟩

theorem lift (h : Rare P q) :
    Rare (B := B) (n := n+1) (fun t b => P (past t) b) q := by
  obtain ⟨S,hS,hp⟩ := h
  refine ⟨_, tendsto_past.eventually hS, ?_⟩
  filter_upwards [hp] with p ha b
  exact le_trans (fraction_injection (Fin.castLE_injective (Nat.le_succ n))
    (fun g : Sample p n => S ⟨p,g⟩ ∧ P ⟨p,g⟩ b)).le (ha b)

/-- A second failure at a new time costs a conditional probability factor.
The new variable is integrated over its entire range. -/
theorem next {T : Event B (n+1)} (h : Rare P q) (ht : FreshRare T r) (hr : ∀ p, 0 ≤ r p) :
    Rare (B := B) (n := n+1) (fun t b => P (past t) b ∧ T t b) (fun p => r p * q p) := by
  obtain ⟨S,hS,hp⟩ := h
  refine ⟨_, tendsto_past.eventually (hS.and ht), ?_⟩
  filter_upwards [hp] with p ha b
  rw [fraction_avg, avg_snoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha b) (hr p))
  rw [fraction_avg, ← avg_mul]
  apply avg_mono
  intro g
  let t : Draw n := ⟨p,g⟩
  change avg (fun y : SL p => ind
    ((S (past (extend t y)) ∧ ∀ i : B p, fraction (fun z : SL p =>
      T (extend (past (extend t y)) z) i) ≤ r p) ∧
        P (past (extend t y)) b ∧ T (extend t y) b)) ≤ r p * ind (S t ∧ P t b)
  have he (y : SL p) : (past (extend t y)).2 = g := past_extend_snd t y
  have he' (y : SL p) : history (Nat.le_succ n) (Fin.snoc g y) = g := he y
  have heq (y : SL p) :
      ((S (past (extend t y)) ∧ ∀ i : B p, fraction (fun z : SL p =>
        T (extend (past (extend t y)) z) i) ≤ r p) ∧
        P (past (extend t y)) b ∧ T (extend t y) b) ↔
      ((S t ∧ ∀ i : B p, fraction (fun z : SL p =>
        T (extend t z) i) ≤ r p) ∧ P t b ∧ T (extend t y) b) := by
    change ((S ⟨p,history (Nat.le_succ n) (Fin.snoc g y)⟩ ∧ ∀ i : B p,
      fraction (fun z : SL p => T (extend ⟨p,history (Nat.le_succ n) (Fin.snoc g y)⟩ z) i) ≤ r p)
      ∧ P ⟨p,history (Nat.le_succ n) (Fin.snoc g y)⟩ b ∧ T (extend t y) b) ↔ _
    rw [he' y]
  simp only [heq]
  by_cases hs : S t ∧ P t b
  · rw [ind_of_true hs, mul_one]
    by_cases hc : ∀ i : B p, fraction (fun z : SL p => T (extend t z) i) ≤ r p
    · have h' := hc b
      rw [fraction_avg] at h'
      exact (avg_mono fun y => ind_mono fun hy => hy.2.2).trans h'
    · exact le_trans (avg_mono (g := fun _ => 0) fun _ =>
        (ind_of_false fun hy => hc hy.1.2).le) ((avg_const _).le.trans (hr p))
  · rw [ind_of_false hs, mul_zero, ← avg_const (X := SL p) 0]
    exact avg_mono fun y => (ind_of_false fun hy => hs ⟨hy.1.1,hy.2.1⟩).le

theorem finish [∀ p, Fintype (B p)] (h : Rare P q) {C a : ℝ} (ha : 0 < a)
    (hcard : ∀ᶠ p in growingPrimes, Fintype.card (B p) * q p ≤ C * size p ^ (-a)) :
    ∀ᶠ t in draws n, ∀ b, ¬P t b := by
  obtain ⟨S,hS,hp⟩ := h
  have hgood : ∀ᶠ t in draws n, ¬∃ b, S t ∧ P t b := by
    refine hp_of_cost (C := C) ha ?_
    filter_upwards [hp,hcard] with p h₁ h₂
    simp only [not_not]
    exact (fraction_exists _ h₁).trans h₂
  exact (hS.and hgood).mono fun _ ht b hb => ht.2 ⟨b,ht.1,hb⟩

end Rare

end
end FixedCayley
