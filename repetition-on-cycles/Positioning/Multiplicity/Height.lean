import Positioning.Multiplicity.Walk

/-!
We take cuts at levels crossed exactly once. This choice is slightly
more economical than revealing all the survivors around an excursion.
Every contaminated level above the old words costs a downward step.
-/
namespace Multiplicity
open Finset
noncomputable section

structure Height (k : ℕ) where
  H : ℕ → ℕ
  start : H 0 = 0
  step : ∀ i < k, H (i+1) = H i + 1 ∨ H i = H (i+1) + 1

namespace Height
variable {k : ℕ} (T : Height k)

def lev (i : Fin k) := min (T.H i) (T.H (i.val+1))

def downs := univ.filter (fun i : Fin k => T.H (i.val+1) < T.H i)

theorem final_height : T.H k + 2 * #T.downs = k := by
  have he (i : Fin k) :
      (T.H (i.val+1) : ℤ) - T.H i = 1 - 2 * (if T.H (i.val+1) < T.H i then 1 else 0) := by
    have := T.step i i.isLt
    split <;> omega
  have ht := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [Fin.sum_univ_eq_sum_range (fun i => (T.H (i+1) : ℤ) - T.H i),
    sum_range_sub (fun i => (T.H i : ℤ)), T.start, sum_sub_distrib,
    ← mul_sum, sum_boole, sum_const, card_univ, Fintype.card_fin] at ht
  simp at ht
  unfold downs
  omega

def clean (L : ℕ) (i : Fin k) : Prop :=
  L < T.lev i ∧ T.lev i ∉ T.downs.image T.lev

open scoped Classical in
def safe (L : ℕ) := univ.filter (T.clean L)

def bad (L : ℕ) := (T.safe L)ᶜ

theorem mem_safe {L : ℕ} {i : Fin k} : i ∈ T.safe L ↔ T.clean L i := by
  classical
  simp [safe]

theorem rises {d : ℕ} (hd : d ∉ T.downs.image T.lev) {i j : ℕ}
    (hi : d < T.H i) (hij : i ≤ j) (hj : j ≤ k) : d < T.H j := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j hij ih =>
    have h := ih (by omega)
    have h' := T.step j (by omega)
    by_contra ht
    let x : Fin k := ⟨j,by omega⟩
    have hx : x ∈ T.downs := mem_filter.mpr ⟨mem_univ _,show T.H (j+1) < T.H j by omega⟩
    apply hd (mem_image.mpr ⟨x,hx,?_⟩)
    change min (T.H j) (T.H (j+1)) = d
    omega

theorem cut {L : ℕ} {i : Fin k} (h : i ∉ T.bad L) :
    L < T.lev i ∧
    (∀ t ≤ i.val, T.H t ≤ T.lev i) ∧ (∀ t, i.val < t → t ≤ k → T.lev i < T.H t) := by
  obtain ⟨h0,h1⟩ := (T.mem_safe.mp (notMem_compl.mp h))
  have hi : T.H (i.val+1) = T.H i + 1 := by
    refine (T.step _ i.isLt).resolve_right (fun he => ?_)
    exact h1 (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by omega⟩,rfl⟩)
  have he : T.lev i = T.H i := min_eq_left (by omega)
  refine ⟨h0,fun t ht => le_of_not_gt fun h' => ?_,fun t ht hk => ?_⟩
  · have := T.rises h1 h' ht i.isLt.le
    omega
  · exact T.rises h1 (i := i.val+1) (by omega) ht hk

theorem crossed {t d : ℕ} (ht : t ≤ k) (hd : d < T.H t) :
    d ∈ univ.image T.lev := by
  induction t with
  | zero => rw [T.start] at hd; omega
  | succ t ih =>
    by_cases h : d < T.H t
    · exact ih (by omega) h
    · have h' := T.step t ht
      refine mem_image.mpr ⟨⟨t,ht⟩,mem_univ _,?_⟩
      change min (T.H t) (T.H (t+1)) = d
      omega

theorem bad_bound (L : ℕ) : #(T.bad L) ≤ L + 1 + 3 * #T.downs := by
  have hr : range (T.H k) ⊆ range (L+1) ∪ T.downs.image T.lev ∪ (T.safe L).image T.lev := by
    intro x hx
    by_cases h : x ∈ range (L+1) ∪ T.downs.image T.lev
    · exact mem_union_left _ h
    simp only [mem_union,mem_range,not_or,not_lt] at h
    obtain ⟨i,_,rfl⟩ := mem_image.mp (T.crossed le_rfl (mem_range.mp hx))
    exact mem_union_right _ (mem_image.mpr ⟨i,T.mem_safe.mpr ⟨h.1,h.2⟩,rfl⟩)
  have hc := (card_le_card hr).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le)) card_image_le))
  rw [card_range,card_range] at hc
  rw [bad,card_compl,Fintype.card_fin]
  have := T.final_height
  omega

theorem exceptional {L : ℕ} (hk : 8*(L+1) ≤ k) (hb : k ≤ 4 * #(T.bad L)) :
    k ≤ 24 * #T.downs := by
  have := T.bad_bound L
  omega

end Height
end
end Multiplicity

