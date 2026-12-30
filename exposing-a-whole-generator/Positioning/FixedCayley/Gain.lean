import Positioning.FixedCayley.Iterations

/-! The common probabilistic conclusion of Sections 5 and 7. Use
increasing excess for spectral edges and increasing loss of radius for
moving spectral counts. The seed can have any fixed power of k in its
prime exponent. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

variable {B : Prime → Type} [∀ p, Fintype (B p)] {R : RankProcess B}
  {k n s N : ℕ} {a b lo hi w c D A τ : ℝ}

omit [∀ p, Fintype (B p)] in
theorem Band.weaken (h : Band R s N lo b) (ha : a ≤ b) : Band R s N lo a := by
  intro j hj hn
  exact (h j hj hn).mono fun t ht i => (ht i).trans (decay_anti _ ha)

def Budget.level (U : Budget k A c D τ) (lo w : ℝ) (j : ℕ) :=
  lo + j * (U.cost * w)

theorem Budget.level_step (U : Budget k A c D τ) (lo w : ℝ) (j : ℕ) :
    U.level lo w (j+1) = U.level lo w j + U.cost * w := by
  simp only [level, Nat.cast_succ]; ring

theorem Budget.level_lower (U : Budget k A c D τ) (hw : 0 < w) (lo : ℝ) (j : ℕ) :
    lo ≤ U.level lo w j := by unfold level; exact le_add_of_nonneg_right (by positivity)

theorem Budget.level_upper (U : Budget k A c D τ) (hw : 0 < w)
    (hfit : lo + ((k : ℝ) ^ τ - 3) * w ≤ hi) {j : ℕ} (hj : j ≤ U.count) :
    U.level lo w j ≤ hi := by
  unfold level
  rw [← mul_assoc]
  refine le_trans ?_ hfit
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right _ hw.le
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg _)) ?_
  linarith [U.fits]

theorem Scheme.iterate (H : Scheme R s N lo hi w c) (U : Budget k A c D τ)
    (hc : ∀ p, (Fintype.card (B p) : ℝ) ≤ size p ^ D)
    (hfit : lo + ((k : ℝ) ^ τ - 3) * w ≤ hi)
    (hseed : Band R s N lo ((k : ℝ) ^ (-A))) {j : ℕ} (hj : j ≤ U.count) :
    Band R s N (U.level lo w j) (U.exponent j) := by
  induction j with
  | zero =>
    simp only [Budget.level, Nat.cast_zero, zero_mul, add_zero]
    exact hseed.weaken U.first
  | succ j ih =>
    have hu := U.level_upper H.width_pos hfit hj
    rw [Budget.level_step] at hu ⊢
    exact (H.gain (U.level_lower H.width_pos _ _) (U.pos j)
      (ih (Nat.le_of_succ_le hj)) hu hc U.card).weaken (U.succ _)

def DiscreteRanks (R : RankProcess B) (D : ℝ) : Prop :=
  ∀ n t i x, R n t i x = 0 ∨ decay t.1 D ≤ R n t i x

theorem Scheme.vanish (H : Scheme R s N lo hi w c) (U : Budget k A c D τ)
    (hc : ∀ p, (Fintype.card (B p) : ℝ) ≤ size p ^ D)
    (hd : DiscreteRanks R D)
    (hfit : lo + ((k : ℝ) ^ τ - 3) * w ≤ hi)
    (hseed : Band R s N lo ((k : ℝ) ^ (-A))) (hs : s ≤ n) (hn : n ≤ N) :
    ∀ᶠ t in draws n, ∀ i, R n t i hi = 0 := by
  have he := H.iterate U hc hfit hseed le_rfl
  have hh := H.thin_mono (U.level_upper H.width_pos hfit le_rfl) (he n hs hn)
  filter_upwards [hh] with t ht i
  have hlt : decay t.1 (U.exponent U.count) < decay t.1 D :=
    Real.rpow_lt_rpow_of_exponent_lt (size_gt_one _) (neg_lt_neg U.last)
  exact (hd n t i hi).resolve_right (not_le.mpr ((ht i).trans_lt hlt))

omit [∀ p, Fintype (B p)] in
theorem discrete_of_counts {r : ℕ} {d : ℝ} {p : Prime} (hd : 0 < d) (hu : d ≤ size p ^ D) :
    (r : ℝ) / d = 0 ∨ decay p D ≤ (r : ℝ) / d := by
  by_cases hr : r = 0
  · simp [hr]
  right
  have h : (1:ℝ) ≤ r := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [decay, Real.rpow_neg (size_pos p).le, ← one_div]
  exact div_le_div₀ (Nat.cast_nonneg _) h hd hu

end
end FixedCayley
