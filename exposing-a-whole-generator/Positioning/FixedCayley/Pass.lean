import Positioning.FixedCayley.Conditional

/-! One rank-improvement pass. After paying h widths, failure in a block
costs at most 2^n p^(-hc/4), on a restriction of probability tending to one.
The induction keeps the restriction common to the blocks. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {B : Prime → Type} {R : RankProcess B} {s N n h : ℕ} {lo hi w c a x : ℝ}

structure Scheme (R : RankProcess B) (s N : ℕ) (lo hi w c : ℝ) : Prop where
  width_pos : 0 < w
  saving_pos : 0 < c
  nonneg : ∀ n t i x, 0 ≤ R n t i x
  anti : ∀ n t i, Antitone (R n t i)
  start : ∀ᶠ t in draws s, ∀ i, R s t i lo ≤ 0
  compare : ∀ n, s ≤ n → n < N → ∀ y, lo ≤ y-w → y ≤ hi → Compare R n y w c

def Band (R : RankProcess B) (s N : ℕ) (x a : ℝ) : Prop :=
  ∀ n, s ≤ n → n ≤ N → Thin R n x a

theorem Scheme.thin_mono (H : Scheme R s N lo hi w c) {y : ℝ} (hxy : x ≤ y)
    (ht : Thin R n x a) : Thin R n y a :=
  ht.mono fun t hg i => (H.anti n t i hxy).trans (hg i)

def passCost (n h : ℕ) (c : ℝ) (p : Prime) : ℝ :=
  2 ^ n * decay p (h * (c/4))

theorem passCost_pos (n h : ℕ) (c : ℝ) (p : Prime) : 0 < passCost n h c p :=
  mul_pos (by positivity) (decay_pos _ _)

theorem passCost_step (n h : ℕ) (c : ℝ) (p : Prime) :
    passCost n (h+1) c p + decay p (c/4) * passCost n h c p =
      passCost (n+1) (h+1) c p := by
  simp only [passCost, Nat.cast_add, Nat.cast_one, add_mul, one_mul, decay_add, pow_succ]
  ring

def Overflow (R : RankProcess B) (n : ℕ) (x b : ℝ) : Event B n :=
  fun t i => n * decay t.1 b < R n t i x

theorem Scheme.pass (H : Scheme R s N lo hi w c) (hx : lo ≤ x) (ha : 0 < a)
    (hr : Band R s N x a) (hs : s ≤ n) (hn : n ≤ N) (hh : x + h * w ≤ hi) :
    Rare (Overflow R n (x + h * w) (cutoff a c)) (passCost n h c) := by
  induction n, hs using Nat.le_induction generalizing h with
  | base =>
    apply Rare.of_hp _ (fun p => (passCost_pos _ _ _ p).le)
    filter_upwards [H.start] with t ht i
    have h₀ : lo ≤ x + h * w :=
      hx.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) H.width_pos.le))
    exact not_lt.mpr (((H.anti _ _ i h₀).trans (ht i)).trans
      (mul_nonneg (Nat.cast_nonneg _) (decay_pos _ _).le))
  | succ n hsn ih =>
    cases h with
    | zero =>
      apply Rare.trivial
      intro p
      simp only [passCost, Nat.cast_zero, zero_mul, decay_zero, mul_one]
      exact one_le_pow₀ (by norm_num)
    | succ h =>
      let y : ℝ := x + (↑(h+1 : ℕ) : ℝ) * w
      have hy : y - w = x + h * w := by simp only [y, Nat.cast_succ]; ring
      have hxy : x ≤ y - w :=
        hy.symm ▸ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) H.width_pos.le)
      have hhi : x + h * w ≤ hi :=
        hy ▸ (sub_le_self y H.width_pos.le).trans hh
      have h₁ := ih (h := h+1) (Nat.le_of_succ_le hn) hh
      have h₂ := ih (h := h) (Nat.le_of_succ_le hn) hhi
      obtain ⟨T,ht,hstep⟩ := (H.compare n hsn hn y (hx.trans hxy) hh).exception ha H.saving_pos
        (fun _ _ => H.nonneg _ _ _ _)
        (H.thin_mono hxy (hr n hsn (Nat.le_of_succ_le hn)))
      refine (h₁.lift.union (h₂.next ht fun _ => (decay_pos _ _).le)).mono ?_
        (Eventually.of_forall fun p => (passCost_step n h c p).le)
      filter_upwards [hstep] with t htest i hov
      obtain ⟨hextra,hord⟩ := htest i
      rw [hy] at hextra
      change ((n+1 : ℕ) : ℝ) * decay t.1 (cutoff a c) < R (n+1) t i y at hov
      rw [Nat.cast_succ, add_mul, one_mul] at hov
      by_cases he : T t i
      · exact Or.inr ⟨lt_of_le_of_lt (le_add_of_nonneg_right (decay_pos _ _).le)
          (hov.trans_le hextra), he⟩
      · exact Or.inl (lt_of_add_lt_add_right (hov.trans_le (hord he)))

variable [∀ p, Fintype (B p)] {D : ℝ}

theorem passCost_small (hB : ∀ p, (Fintype.card (B p) : ℝ) ≤ size p ^ D)
    (n h : ℕ) (c : ℝ) (p : Prime) :
    Fintype.card (B p) * passCost n h c p ≤
      2 ^ n * size p ^ (-(h * (c/4) - D)) := by
  calc
    _ ≤ size p ^ D * passCost n h c p :=
      mul_le_mul_of_nonneg_right (hB p) (passCost_pos _ _ _ _).le
    _ = _ := by
      rw [passCost, mul_left_comm, decay, ← Real.rpow_add (size_pos p)]
      congr 2
      ring

theorem Scheme.gain (H : Scheme R s N lo hi w c) (hx : lo ≤ x) (ha : 0 < a)
    (hr : Band R s N x a) (hh : x + h * w ≤ hi)
    (hB : ∀ p, (Fintype.card (B p) : ℝ) ≤ size p ^ D) (hD : D < h * (c/4)) :
    Band R s N (x + h * w) (improve a c) := by
  intro n hs hn
  have hp := (H.pass hx ha hr hs hn hh).finish (sub_pos.mpr hD)
    (Eventually.of_forall (passCost_small hB n h c))
  unfold Thin
  filter_upwards [hp, hp_prime (decay_absorb (n : ℝ) (improve_lt ha H.saving_pos))] with t ht hq i
  exact (not_lt.mp (ht i)).trans hq

end
end FixedCayley
