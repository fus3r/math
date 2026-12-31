import Positioning.Layers.Chain
import Mathlib.Data.Nat.Find

/-! Stratify the points by the first nonfixed private orbit. -/
namespace Multiplicity.Layers
open scoped Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]


namespace Chain

variable {κ : K →* G} (A : Chain κ) (ρ : G →* Equiv.Perm X)

def still (r : ℕ) (x : X) := Fixed ((sets ρ).comp κ) (A.cell ρ r x)

theorem cut (x : X) : ∃ r, r = A.h + 1 ∨ ¬A.still ρ r x :=
  ⟨_,Or.inl rfl⟩

def height (x : X) := Nat.find (A.cut ρ x)

theorem max_height (x : X) : A.height ρ x ≤ A.h + 1 :=
  Nat.find_min' (A.cut ρ x) (Or.inl rfl)

theorem smaller {r : ℕ} {x : X} (hr : r < A.height ρ x) : A.still ρ r x :=
  by_contra fun hh => Nat.find_min (A.cut ρ x) hr (Or.inr hh)

theorem moved {r : ℕ} {x : X} (hr : r = A.height ρ x) (hb : r ≤ A.h) :
    ¬A.still ρ r x := by
  subst r
  exact (Nat.find_spec (A.cut ρ x)).resolve_left (Nat.ne_of_lt (Nat.lt_succ_of_le hb))

theorem active {x : X} (hx : ¬Fixed (ρ.comp κ) x) : A.height ρ x ≤ A.h := by
  by_contra! hh
  apply hx
  intro k
  have he : sets ρ (κ k) (A.cell ρ A.h x) = _ := A.smaller ρ hh k
  rw [A.transport] at he
  obtain ⟨d,hd,h⟩ := (A.related ρ).mp he.symm
  rw [A.bottom,Subgroup.mem_bot] at hd
  rw [hd,map_one,Equiv.Perm.one_apply] at h
  exact h.symm

def parent : ℕ → X → Set X
  | 0, _ => ∅
  | r+1, x => A.cell ρ r x

def label (x : X) : Fin (A.h+2) × Set X :=
  (⟨A.height ρ x,Nat.lt_succ_of_le (A.max_height ρ x)⟩,A.parent ρ (A.height ρ x) x)

theorem label_iff {x : X} {y : Fin (A.h+2) × Set X} :
    A.label ρ x = y ↔ A.height ρ x = y.1.val ∧ A.parent ρ y.1.val x = y.2 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h₁,h₂⟩
    exact Prod.ext (Fin.ext h₁) (by change A.parent ρ (A.height ρ x) x = _; rwa [h₁])

theorem common {r : ℕ} {x : X} {a : G} {k : K} (ha : a ∈ A.N 0)
    (hx : A.still ρ r x) (hy : A.still ρ r (ρ (a*κ k) x)) :
    A.cell ρ r (ρ (a*κ k) x) = A.cell ρ r x := by
  have he : sets ρ (κ k) (A.cell ρ r x) = _ := hx k
  have hh : A.cell ρ r (ρ (a*κ k) x) = sets ρ a (A.cell ρ r x) := by
    rw [← A.transport,act,he]
  rw [hh]
  apply rigid_move κ _ (A.rigid a ha) hx
  exact hh ▸ (show Fixed ((sets ρ).comp κ) (A.cell ρ r (ρ (a*κ k) x)) from hy)

theorem same_parent {r : ℕ} {x : X} {a : G} {k : K} (ha : a ∈ A.N 0)
    (hx : r ≤ A.height ρ x) (hy : r ≤ A.height ρ (ρ (a*κ k) x)) :
    A.parent ρ r (ρ (a*κ k) x) = A.parent ρ r x := by
  cases r with
  | zero => rfl
  | succ r => exact A.common ρ ha (A.smaller ρ hx) (A.smaller ρ hy)

theorem unique {r : ℕ} {x y : X} (hx : A.still ρ r x) (hy : A.still ρ r y)
    (he : A.parent ρ r x = A.parent ρ r y) (hn : r ≠ 0) :
    A.cell ρ r x = A.cell ρ r y := by
  cases r with
  | zero => contradiction
  | succ r =>
    obtain ⟨d,hd,rfl⟩ := (A.related ρ).mp he
    rw [← A.transport]
    apply Eq.symm
    apply rigid_move κ _ (A.rigid d (A.sub _ hd)) hx
    rw [A.transport]
    exact hy

end Chain

end
end Multiplicity.Layers

