import Positioning.Words.Action
import Positioning.Words.Wedge

/-! Detecting separation in projective space by a scalar two by two minor. -/
namespace Multiplicity.Words
open List
noncomputable section

variable {F I D A : Type*} [Field F] {m : ℕ}

theorem proportional {X Y : D → F} (hy : Y ≠ 0) (h : ¬Apart X Y) :
    ∃ c : F, X = c • Y := by
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hy
  change Y d ≠ 0 at hd
  refine ⟨X d / Y d,?_⟩
  funext a
  have he : det X Y a d = 0 := by by_contra hn; exact h ⟨a,d,hn⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hd]
  exact sub_eq_zero.mp he

theorem Apart.neg_left {X Y : D → F} (h : Apart X Y) : Apart (-X) Y := by
  obtain ⟨a,b,hd⟩ := h
  exact ⟨b,a,by simpa [det,sub_eq_add_neg,add_comm] using hd⟩

theorem Apart.neg_right {X Y : D → F} (h : Apart X Y) : Apart X (-Y) := by
  obtain ⟨a,b,hd⟩ := h
  exact ⟨b,a,by simpa [det,sub_eq_add_neg,add_comm] using hd⟩

variable {K : Type*} [Group K] (π : K →* Equiv.Perm D)

def FreeLine (X : D → F) : Prop :=
  X ≠ 0 ∧ ∀ g : K, ∀ c : F, move (π g) X = c • X → g = 1

variable {π} {X : D → F}

theorem transport_line (hx : X ≠ 0) {g k : K}
    (h : ¬Apart (move (π g) X) (move (π k) X)) :
    ∃ c : F, move (π (k⁻¹*g)) X = c • X := by
  obtain ⟨c,hc⟩ := proportional (move_ne (π k) hx) h
  refine ⟨c,?_⟩
  rw [map_mul,move_mul,hc,show move (π k⁻¹) (c • move (π k) X) =
    c • move (π k⁻¹) (move (π k) X) from rfl,← move_mul,← map_mul,inv_mul_cancel,
    map_one,move_one]

theorem FreeLine.apart (hx : FreeLine π X) {g k : K} (h : g ≠ k) :
    Apart (move (π g) X) (move (π k) X) := by
  by_contra hn
  obtain ⟨c,hc⟩ := transport_line hx.1 hn
  exact h (inv_mul_eq_one.mp (hx.2 _ c hc)).symm

end
end Multiplicity.Words

