import Positioning.FixedCayley.Rare

/-! Conditional rank cost and a uniform bound on the chance of an
exceptional step. The new exponent can grow even after passing the mixing
exponent. No estimate is conditional on the fresh bulk test succeeding. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {a b c C : ℝ} {p : Prime} {n : ℕ}

def decay (p : Prime) (a : ℝ) : ℝ := size p ^ (-a)
theorem decay_pos (p : Prime) (a : ℝ) : 0 < decay p a :=
  Real.rpow_pos_of_pos (size_pos p) _

theorem decay_anti (p : Prime) {a b : ℝ} (h : a ≤ b) : decay p b ≤ decay p a :=
  Real.rpow_le_rpow_of_exponent_le (size_gt_one p).le (neg_le_neg h)

theorem decay_add (p : Prime) (a b : ℝ) : decay p (a+b) = decay p a * decay p b := by
  rw [decay, neg_add, Real.rpow_add (size_pos p)]; rfl

@[simp] theorem decay_zero (p : Prime) : decay p 0 = 1 := by simp [decay]

theorem decay_absorb (C : ℝ) (h : a < b) :
    ∀ᶠ p in growingPrimes, C * decay p b ≤ decay p a :=
  absorb_prime C (neg_lt_neg h)

/-- We need the weighted estimate only for indicator weights. The cost
is measured in units of the block dimension. -/
def Weighted (p : Prime) (C c m : ℝ) (Z : SL p → ℝ) : Prop :=
  ∀ P : SL p → Prop, avg (fun y => ind (P y) * Z y) ≤
    C * (m ^ 2 * fraction P + decay p c * m)

theorem Weighted.mono {m M : ℝ} {Z : SL p → ℝ} (h : Weighted p C c m Z)
    (hC : 0 ≤ C) (hm : 0 ≤ m) (hmM : m ≤ M) : Weighted p C c M Z := by
  intro P
  refine (h P).trans ?_
  have := fraction_nonneg P
  have := decay_pos p c
  gcongr

theorem Weighted.scale {m L : ℝ} {Z : SL p → ℝ} (h : Weighted p C c m Z) (hl : 0 ≤ L) :
    Weighted p (L * C) c m (fun y => L * Z y) := by
  intro P
  simp only [mul_left_comm (ind _) L, avg_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h P) hl

theorem Weighted.add {m D : ℝ} {Z W : SL p → ℝ} (h : Weighted p C c m Z)
    (h' : Weighted p D c m W) :
    Weighted p (C + D) c m (fun y => Z y + W y) := by
  intro P
  simp only [mul_add (ind _), avg_add, add_mul]
  exact add_le_add (h P) (h' P)

theorem tail_indicator {X : Type} [Fintype X] (z : X → ℝ) (u : ℝ) :
    u * fraction (fun y => u < z y) ≤ avg (fun y => ind (u < z y) * z y) := by
  rw [fraction_avg, ← avg_mul]
  apply avg_mono
  intro y
  by_cases hy : u < z y
  · simp [hy, hy.le]
  · simp [hy]

def cutoff (a c : ℝ) : ℝ := a + min a c / 2
def improve (a c : ℝ) : ℝ := a + min a c / 4

theorem improve_pos (ha : 0 < a) (hc : 0 < c) : 0 < improve a c :=
  add_pos ha (div_pos (lt_min ha hc) (by norm_num))

theorem improve_lt (ha : 0 < a) (hc : 0 < c) : improve a c < cutoff a c := by
  unfold improve cutoff
  linarith [lt_min ha hc]

private theorem weighted_tail_aux {m u d q f : ℝ} (hu : 0 < u) (hf : 0 ≤ f)
    (h : u * f ≤ C * (m ^ 2 * f + d * m))
    (h₁ : 2 * C * (m * m) ≤ u) (h₂ : 2 * C * (d * m) ≤ u * q) : f ≤ q := by
  apply (mul_le_mul_iff_right₀ hu).mp
  linarith [mul_le_mul_of_nonneg_right h₁ hf]

theorem weighted_tail (ha : 0 < a) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ p in growingPrimes, ∀ Z : SL p → ℝ, Weighted p C c (decay p a) Z →
      fraction (fun y => decay p (cutoff a c) < Z y) ≤ decay p (c/4) := by
  have h₁ : cutoff a c < a+a := by unfold cutoff; linarith [min_le_left a c]
  have h₂ : cutoff a c + c/4 < c+a := by unfold cutoff; linarith [min_le_right a c]
  filter_upwards [decay_absorb (2*C) h₁,decay_absorb (2*C) h₂] with p hp hq Z hZ
  rw [decay_add] at hp
  rw [decay_add, decay_add] at hq
  exact weighted_tail_aux (decay_pos _ _) (fraction_nonneg _)
    ((tail_indicator Z _).trans (hZ _)) hp hq

variable {B : Prime → Type}
abbrev RankProcess (B : Prime → Type) :=
  (n : ℕ) → (t : Draw n) → B t.1 → ℝ → ℝ
abbrev Cost (B : Prime → Type) (n : ℕ) := (t : Draw n) → B t.1 → ℝ

/-- At threshold x the ordinary comparison pays Z while one extra width
makes the comparison free. A deterministic per-step drift may already
be included in the definition of R. -/
def Compare (R : RankProcess B) (n : ℕ) (x w c : ℝ) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (Z : Cost B (n+1)),
    (∀ᶠ t in draws (n+1), ∀ i,
      R (n+1) t i x ≤ R n (past t) i x + Z t i ∧
      R (n+1) t i x ≤ R n (past t) i (x-w)) ∧
    ∀ᶠ t in draws n, ∀ i,
      Weighted t.1 C c (R n t i (x-w)) (fun y => Z (extend t y) i)

def Thin (R : RankProcess B) (n : ℕ) (x a : ℝ) : Prop :=
  ∀ᶠ t in draws n, ∀ i, R n t i x ≤ decay t.1 a

variable {R : RankProcess B} {w x : ℝ}

theorem Compare.exception (h : Compare R n x w c) (ha : 0 < a) (hc : 0 < c)
    (hn : ∀ t i, 0 ≤ R n t i (x-w)) (hr : Thin R n (x-w) a) :
    ∃ T : Event B (n+1), FreshRare T (fun p => decay p (c/4)) ∧
      ∀ᶠ t in draws (n+1), ∀ i,
        R (n+1) t i x ≤ R n (past t) i (x-w) ∧
        (¬ T t i → R (n+1) t i x ≤ R n (past t) i x + decay t.1 (cutoff a c)) := by
  obtain ⟨C,hC,Z,hs,hw⟩ := h
  refine ⟨fun t i => decay t.1 (cutoff a c) < Z t i, ?_, ?_⟩
  · unfold FreshRare
    filter_upwards [hr,hw,hp_prime (weighted_tail ha hc C)] with t h₁ h₂ h₃ i
    exact h₃ _ ((h₂ i).mono hC (hn t i) (h₁ i))
  · exact hs.mono fun t ht i => ⟨(ht i).2,fun h =>
      (ht i).1.trans (add_le_add_right (not_lt.mp h) _)⟩

end
end FixedCayley
