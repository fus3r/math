import Positioning.Multiplicity.Prefix

/-!
Relative words and moving private factors. The same prefix identities
are used in the core and in the projected free group.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {k : ℕ}

theorem ratio_eq (p q : Path G k) {i j : Fin k} (h : i ≤ j)
    (he : ∀ a, i ≤ a → a < j → p a = q a) :
    before p i * (before q i)⁻¹ = before p j * (before q j)⁻¹ := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    induction j using Fin.induction with
    | zero =>
      have : i = 0 := le_antisymm h (Fin.zero_le _)
      rw [this]
    | succ j ih =>
      rcases h.eq_or_lt with rfl|h'
      · rfl
      have hh := Fin.le_castSucc_iff.mpr h'
      rw [ih hh (fun a ha ht => he a ha (ht.trans Fin.castSucc_lt_succ)),
        before_next,before_next,he _ hh Fin.castSucc_lt_succ]
      group

def segment (D : Finset (Fin k)) (i j : Fin k) : Prop :=
  ∀ a, min i j ≤ a → a ≤ max i j → a ∈ D

def attached (D : Finset (Fin k)) (i : Fin k) : Prop := ∀ j ≤ i, j ∈ D

theorem segment.symm {D : Finset (Fin k)} {i j : Fin k} (h : segment D i j) :
    segment D j i := by simpa only [segment,min_comm j i,max_comm j i] using h

theorem segment.first {D : Finset (Fin k)} {i j : Fin k} (h : segment D i j) :
    i ∈ D := h i (min_le_left _ _) (le_max_left _ _)

theorem segment.ratio {D : Finset (Fin k)} {i j : Fin k} (h : segment D i j)
    {p q : Path G k} (he : ∀ a ∈ D, p a = q a) :
    before p i * (before q i)⁻¹ = before p j * (before q j)⁻¹ := by
  rcases le_total i j with ht|ht
  · exact ratio_eq p q ht fun a ha hb => he a (h a ((min_le_left _ _).trans ha)
      (hb.le.trans (le_max_right _ _)))
  · exact (ratio_eq p q ht fun a ha hb => he a (h a ((min_le_right _ _).trans ha)
      (hb.le.trans (le_max_left _ _)))).symm

theorem attached.eq {D : Finset (Fin k)} {i : Fin k} (h : attached D i)
    {p q : Path G k} (he : ∀ a ∈ D, p a = q a) : before p i = before q i := by
  cases k with
  | zero => exact i.elim0
  | succ k =>
    have hh := ratio_eq p q (Fin.zero_le i) (fun a _ ha => he a (h a ha.le))
    rw [before_zero,before_zero,inv_one,mul_one] at hh
    exact mul_inv_eq_one.mp hh.symm

def moved (g x : G) := g * x * g⁻¹

@[simp] theorem moved_one (x : G) : moved 1 x = x := by simp [moved]

theorem moved_mul (a b x : G) : moved (a*b) x = moved a (moved b x) := by
  unfold moved; group

def privatePath (a p : Path G k) : Path G k := fun i => moved (before p i) (a i)

theorem split_prefix (a p : Path G k) (t : Fin k) :
    before (fun i => a i * p i) t =
      before (privatePath a p) t * before p t := by
  cases k with
  | zero => exact t.elim0
  | succ k =>
    induction t using Fin.induction with
    | zero => simp
    | succ j ih =>
      rw [before_next,before_next,before_next,ih]
      unfold privatePath moved
      group

theorem split_full (a p : Path G k) :
    join (fun i => a i * p i) = join (privatePath a p) * join p := by
  cases k with
  | zero => simp [join]
  | succ k =>
    rw [before_last,before_last,before_last,split_prefix]
    unfold privatePath moved
    group


end
end Multiplicity

