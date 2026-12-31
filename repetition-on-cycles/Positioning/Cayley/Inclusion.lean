import Positioning.Cayley.Gaps

/-!
The introductory equivalence at M = 1. The input labels must exclude the
identity and distinguish inverse pairs. Inclusion minimality is formulated
for the actual set of group elements.
-/
namespace MultiplicityAudit
open Cayley List

variable {G I : Type*} [Group G] {s : I → G} {i : I}

theorem distinct (hd : Directions s) : Function.Injective s := by
  intro i j h
  exact hd.separate (i,true) (j,false) (by simp [value,h])

variable [DecidableEq I]

theorem eval_avoiding {w : Word I} (h : occurrences i w = 0) :
    eval s w ∈ omitGen s i := by
  induction w with
  | nil => exact (omitGen s i).one_mem
  | cons a w ih =>
    have hn : a.1 ≠ i := by
      intro he
      simp [occurrences,he] at h
    have hm : value s a ∈ omitGen s i := by
      unfold value
      split
      · exact mem_omitGen hn
      · exact (omitGen s i).inv_mem (mem_omitGen hn)
    rw [eval_cons]
    exact (omitGen s i).mul_mem hm (ih (by simpa [occurrences,hn] using h))

/-- The only occurrence can be isolated regardless of its direction. -/
theorem one_use {w : Word I} (he : eval s w = 1) (h : occurrences i w = 1) :
    s i ∈ omitGen s i := by
  have hh : i ∈ w.map Prod.fst := count_pos_iff.mp (show 0 < occurrences i w by omega)
  obtain ⟨⟨j,b⟩,ha,hji⟩ := mem_map.mp hh
  change j = i at hji
  subst j
  obtain ⟨u,v,rfl⟩ := append_of_mem ha
  have hc : occurrences i u + (occurrences i v + 1) = 1 := by
    simpa only [occurrences, map_append, map_cons, count_append, count_cons_self] using h
  have hu : eval s u ∈ omitGen s i := eval_avoiding (by omega)
  have hv : eval s v ∈ omitGen s i := eval_avoiding (by omega)
  rw [eval_append, eval_cons] at he
  have hval : value s (i,b) ∈ omitGen s i := by
    have hy := eq_inv_of_mul_eq_one_right he
    rw [← mul_inv_eq_of_eq_mul hy.symm]
    exact (omitGen s i).mul_mem ((omitGen s i).inv_mem hu) ((omitGen s i).inv_mem hv)
  cases b <;> simpa [value] using hval

theorem minimal_one_iff_omitted (hd : Directions s) :
    Minimal 1 s ↔ ∀ i, s i ∉ omitGen s i := by
  refine ⟨fun hm => hm.omitted,fun h => ⟨hd,?_⟩⟩
  intro w hw i hi
  by_contra hn
  exact h i (one_use hw.2.1 (by omega))

def InclusionMinimal (S : Set G) : Prop :=
  Subgroup.closure S = ⊤ ∧ ∀ T : Set G, T ⊂ S → Subgroup.closure T ≠ ⊤

theorem minimal_one_iff (hd : Directions s) (hg : Subgroup.closure (Set.range s) = ⊤) :
    Minimal 1 s ↔ InclusionMinimal (Set.range s) := by
  rw [minimal_one_iff_omitted hd]
  constructor
  · intro hm
    refine ⟨hg,?_⟩
    intro T ht he
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := Set.exists_of_ssubset ht
    have hle : Subgroup.closure T ≤ omitGen s i := by
      apply Subgroup.closure_mono
      intro x hx
      obtain ⟨j,rfl⟩ := ht.1 hx
      exact ⟨j,fun hj => hi (hj ▸ hx),rfl⟩
    exact hm i (hle (show s i ∈ Subgroup.closure T by rw [he]; trivial))
  · rintro ⟨_,h⟩ i hi
    let T := s '' {j | j ≠ i}
    have hs : T ⊆ Set.range s := by
      rintro x ⟨j,_,rfl⟩
      exact ⟨j,rfl⟩
    have ht : T ⊂ Set.range s := by
      refine (Set.ssubset_iff_of_subset hs).mpr ⟨s i,⟨i,rfl⟩,?_⟩
      rintro ⟨j,hj,hji⟩
      exact hj (distinct hd hji)
    apply h T ht
    apply top_unique
    rw [← hg, Subgroup.closure_le]
    rintro x ⟨j,rfl⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · exact mem_omitGen hj

end MultiplicityAudit
