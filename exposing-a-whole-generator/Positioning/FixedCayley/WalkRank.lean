import Positioning.FixedCayley.Walk
import Positioning.FixedCayley.Gain

/-! Spectral rank in a block and the application of the rank recursion
to (path). The input tests here are phrased at a single excess x, before
the deterministic drift is absorbed. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open Module
variable {k s n : ℕ} {a : Weights} {w c τ A ℓ x : ℝ}

def rankAt (a : Weights) (t : Draw n) (i : Index t.1) (x : ℝ) : ℝ :=
  (countAbove (H a t i) (wall a n + x) : ℝ) / (block t.1 i).dim

theorem rankAt_anti (a : Weights) (t : Draw n) (i : Index t.1) :
    Antitone (rankAt a t i) := by
  intro x y hxy
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (countAbove_anti _ (add_le_add_right hxy _))) (Nat.cast_nonneg _)

theorem rankAt_zero {t : Draw n} {i : Index t.1} :
    rankAt a t i x = 0 ↔ Upper (H a t i) (wall a n + x) := by
  have hd : ((block t.1 i).dim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Block.dim_pos _).ne'
  rw [rankAt,div_eq_zero_iff, or_iff_left hd,Nat.cast_eq_zero,countAbove_zero]

theorem rankAt_nonneg (a : Weights) (t : Draw n) (i : Index t.1) (x : ℝ) :
    0 ≤ rankAt a t i x := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

def shifted (a : Weights) (ℓ : ℝ) : RankProcess Index :=
  fun n t i x => rankAt a t i (x + n * ℓ)

theorem discrete_shifted (a : Weights) (ℓ : ℝ) : DiscreteRanks (shifted a ℓ) 4 :=
  fun _ _ _ _ => discrete_of_counts (Nat.cast_pos.mpr (Block.dim_pos _)) (block_dim _ _)

/-- The conditional bound is on the raw cost Z before imposing either
of the comparisons involving the fresh sample. -/
def Move (a : Weights) (n : ℕ) (x w ℓ c : ℝ) : Prop :=
  ∃ (C : ℝ) (_ : 0 ≤ C) (Z : Cost Index (n+1)),
    (∀ᶠ t in draws (n+1), ∀ i,
      rankAt a t i (x+ℓ) ≤ rankAt a (past t) i x + Z t i ∧
      rankAt a t i (x+w) ≤ rankAt a (past t) i x) ∧
    ∀ᶠ t in draws n, ∀ i,
      Weighted t.1 C c (rankAt a t i (x-w)) (fun y => Z (extend t y) i)

theorem move_compare (hℓ : 0 ≤ ℓ)
    (h₁ : Move a n (x+n*ℓ) w ℓ c) (h₂ : Move a n (x-w+n*ℓ) w ℓ c) :
    Compare (shifted a ℓ) n x w c := by
  obtain ⟨C,hC,Z,h₁,hz⟩ := h₁
  obtain ⟨_,_,_,h₂,_⟩ := h₂
  refine ⟨C,hC,Z,?_,?_⟩
  · filter_upwards [h₁,h₂] with t ht hu i
    unfold shifted
    constructor
    · rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (ht i).1
    · refine (rankAt_anti _ _ _ ?_).trans (hu i).2
      rw [Nat.cast_succ]
      linarith
  · unfold shifted
    rw [show x - w + n * ℓ = x + n * ℓ - w by ring]
    exact hz

def toll (k : ℕ) (w : ℝ) := w / (2 * (k : ℝ))
def total (k : ℕ) (τ w : ℝ) := (k : ℝ)^τ * w

theorem toll_pos (hk : 2 ≤ k) (hw : 0 < w) : 0 < toll k w :=
  div_pos hw (by linarith [cast_two hk])

theorem toll_le (hk : 2 ≤ k) (hw : 0 < w) (hn : n ≤ 2*k) : n * toll k w ≤ w := by
  have hh : (n : ℝ) ≤ 2 * k := by exact_mod_cast hn
  rw [toll, ← mul_div_assoc, div_le_iff₀ (by linarith [cast_two hk]), mul_comm w]
  exact mul_le_mul_of_nonneg_right hh hw.le

def Seed (a : Weights) (s k : ℕ) (A : ℝ) : Prop :=
  ∀ n, s ≤ n → n ≤ s+k → ∀ᶠ t in draws n, ∀ i,
    rankAt a t i ((k : ℝ)^(-2 : ℝ)) ≤ decay t.1 ((k : ℝ)^(-A))

def Moves (a : Weights) (s k : ℕ) (τ w c : ℝ) : Prop :=
  ∀ n, s ≤ n → n < s+k → ∀ x, 2*w ≤ x → x ≤ total k τ w →
    Move a n x w (toll k w) c

theorem Path.scheme (h : Path k s a) (hk : 2 ≤ k) (hw : 0 < w) (hc : 0 < c)
    (ht : Moves a s k τ w c) :
    Scheme (shifted a (toll k w)) s (s+k) (2*w) (total k τ w - w) w c where
  width_pos := hw
  saving_pos := hc
  nonneg := fun _ _ _ _ => rankAt_nonneg _ _ _ _
  anti := fun _ _ _ _ _ hab => rankAt_anti _ _ _ (add_le_add_left hab _)
  start := by
    refine Eventually.of_forall fun t i => le_of_eq (rankAt_zero.mpr ?_)
    apply (h.initial (block t.1 i).unitary t.2).mono
    exact le_add_of_nonneg_right (by have := toll_pos hk hw; positivity)
  compare := by
    intro n hs hn y hlow hhigh
    have hu := toll_le hk hw (show n ≤ 2*k by have := h.length; omega)
    have hl := (toll_pos hk hw).le
    have hp : 0 ≤ (n : ℝ) * toll k w := mul_nonneg (Nat.cast_nonneg _) hl
    exact move_compare hl (ht n hs hn _ (by linarith) (by linarith))
      (ht n hs hn _ (by linarith) (by linarith))

theorem Path.gain (h : Path k s a) (hk : 2 ≤ k) (hw : (k : ℝ)^(-2 : ℝ) ≤ w)
    (hc : 0 < c) (U : Budget k A c 4 τ) (hs : Seed a s k A)
    (ht : Moves a s k τ w c) (hn : s ≤ n) (hN : n ≤ s+k) :
    WalkBound a n (total k τ w) := by
  have hk' : 0 < (k : ℝ) := by linarith [cast_two hk]
  have hw' : 0 < w := lt_of_lt_of_le (Real.rpow_pos_of_pos hk' _) hw
  have he := h.scheme hk hw' hc ht
  have seed : Band (shifted a (toll k w)) s (s+k) (2*w) ((k : ℝ)^(-A)) := by
    intro j h₁ h₂
    unfold Thin shifted
    have h₃ : 0 ≤ (j : ℝ) * toll k w :=
      mul_nonneg (Nat.cast_nonneg _) (toll_pos hk hw').le
    filter_upwards [hs j h₁ h₂] with t hg i
    exact (rankAt_anti _ _ _ (by linarith)).trans (hg i)
  have hz := he.vanish U index_card (discrete_shifted _ _) (by unfold total; linarith)
    seed hn hN
  have hu := toll_le hk hw' (show n ≤ 2*k by have := h.length; omega)
  filter_upwards [hz] with t hh i
  exact (rankAt_zero.mp (hh i)).mono (by linarith)

end
end FixedCayley
