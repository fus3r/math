import Positioning.Cayley.Cycles

/-! A relation made of alternating occurrences and nonempty shortest gaps
has a proper minimal subrelation still using the distinguished generator. -/
namespace Cayley
open List
variable {G I : Type*} [Group G] [DecidableEq I] {s : I → G} {i : I}

private structure Chain (s : I → G) (i : I) (w : Word I) (p : Prop) : Prop where
  safe : Protected s i w
  last : ∃ a : Letter I, w.getLast? = some a ∧ (a.1 = i ↔ p)

namespace Chain
variable {u v : Word I} {p q : Prop}

private theorem next (h : Directions s) (hu : Chain s i u p)
    (hv : Protected s i v) (hne : v ≠ []) (hs : ∀ a ∈ v, a.1 = i ↔ q)
    (opp : p ↔ ¬q) : Chain s i (u ++ v) q := by
  have last : ∀ (w : Word I), w ≠ [] → ∀ t, (t ++ w).getLast? = w.getLast? := by
    intro w hw t
    rw [getLast?_append, getLast?_eq_some_getLast hw]
    rfl
  constructor
  · intro l hl hn he
    rcases infix_append_iff_ne_nil.mp hl with ha | hb | ⟨a,b,ha,hb,rfl,⟨t,ht⟩,hp⟩
    · exact hu.safe _ ha hn he
    · exact hv _ hb hn he
    obtain ⟨z,hz,hz'⟩ := hu.last
    rw [← ht, last a ha] at hz
    obtain ⟨y,hy⟩ := exists_mem_of_ne_nil b hb
    have hy' := hs y (hp.subset hy)
    have hzmem := mem_of_getLast? hz
    constructor
    · have hla := length_pos_iff.mpr ha
      have hlb := length_pos_iff.mpr hb
      rw [length_append]
      by_contra! hsmall
      obtain ⟨x,rfl⟩ := length_eq_one_iff.mp (show a.length = 1 by omega)
      obtain ⟨x',rfl⟩ := length_eq_one_iff.mp (show b.length = 1 by omega)
      simp only [mem_singleton] at hzmem hy
      subst x x'
      have hxy := h.separate z y (by simpa using he)
      by_cases hq : q
      · exact opp.mp (hz'.mp (hxy.trans (hy'.mpr hq))) hq
      · exact hq (hy'.mp (hxy.symm.trans (hz'.mpr (opp.mpr hq))))
    · apply count_pos_iff.mpr
      by_cases hq : q
      · exact mem_map.mpr ⟨y, mem_append_right _ hy, hy'.mpr hq⟩
      · exact mem_map.mpr ⟨z, mem_append_left _ hzmem, hz'.mpr (opp.mpr hq)⟩
  · refine ⟨v.getLast hne, ?_, hs _ (getLast_mem hne)⟩
    rw [last v hne, getLast?_eq_some_getLast hne]

private theorem letter (h : Directions s) (b : Bool) : Chain s i [(i,b)] True := by
  refine ⟨?_,⟨(i,b), rfl, by simp⟩⟩
  intro v hv hn he
  have hl := hv.length_le
  have hp := length_pos_iff.mpr hn
  rw [length_singleton] at hl
  have heq := hv.eq_of_length (by simp; omega)
  rw [heq] at he
  cases b <;> simp [value,h.nontrivial i] at he

private theorem add_letter (h : Directions s) (hu : Chain s i u False) (b : Bool) :
    Chain s i (u ++ [(i,b)]) True :=
  next h hu (letter h b).safe (by simp) (by simp) (by simp)

private theorem add_gap (h : Directions s) (hu : Chain s i u True)
    (hn : v ≠ []) (hc : occurrences i v = 0) (hv : Protected s i v) :
    Chain s i (u ++ v) False := by
  apply next h hu hv hn _ (by simp)
  intro a ha
  exact iff_false_intro fun he => count_eq_zero.mp hc (mem_map.mpr ⟨a,ha,he⟩)

end Chain

/-- Deleting a generator from a 1-minimal set excludes it from the subgroup. -/
theorem Minimal.omitted (h : Minimal 1 s) (i : I) : s i ∉ omitGen s i := by
  intro hm
  obtain ⟨u,hn,hu,hc,hp⟩ := shortest_gap hm (h.nontrivial i)
  have hc' := Chain.add_gap h.toDirections (Chain.letter h.toDirections false) hn hc hp
  apply h.no_return (by simp) hc'.safe (by rw [occurrences_append, hc, occurrences_single])
  simp [hu,value]

/-- In a 2-minimal set the omitted subgroup meets its conjugate trivially. -/
theorem Minimal.separation (h : Minimal 2 s) {x : G}
    (hx : x ∈ omitGen s i) (hconj : s i * x * (s i)⁻¹ ∈ omitGen s i) : x = 1 := by
  by_contra hn
  have hne : (s i * x * (s i)⁻¹)⁻¹ ≠ 1 := by
    simp only [ne_eq, inv_eq_one, mul_inv_eq_one]
    exact fun he => hn (mul_left_cancel (he.trans (mul_one _).symm))
  obtain ⟨u,hnu,hu,hcu,hpu⟩ := shortest_gap hx hn
  obtain ⟨v,hnv,hv,hcv,hpv⟩ := shortest_gap ((omitGen s i).inv_mem hconj) hne
  have d := h.toDirections
  have c := Chain.add_gap d (Chain.letter d true) hnu hcu hpu
  have c' := Chain.add_gap d (Chain.add_letter d c false) hnv hcv hpv
  apply h.no_return (by simp) c'.safe (by
    simp only [occurrences_append, occurrences_single, hcu,hcv]; omega)
  simp only [eval_append, eval_cons, eval_nil, hu, hv, value]
  simp

/-- Four occurrences suffice to rule out commuting with one's conjugate. -/
theorem Minimal.conjugate (h : Minimal 4 s) {x : G} (hx : x ∈ omitGen s i)
    (hc : Commute x (s i * x * (s i)⁻¹)) : x = 1 := by
  by_contra hn
  obtain ⟨u,hnu,hu,hcu,hpu⟩ := shortest_gap hx hn
  obtain ⟨v,hnv,hv,hcv,hpv⟩ := shortest_gap ((omitGen s i).inv_mem hx)
    (inv_ne_one.mpr hn)
  have d := h.toDirections
  have c := Chain.add_gap d (Chain.letter d true) hnu hcu hpu
  have c' := Chain.add_gap d (Chain.add_letter d c false) hnv hcv hpv
  have c'' := Chain.add_gap d (Chain.add_letter d c' true) hnv hcv hpv
  have c''' := Chain.add_gap d (Chain.add_letter d c'' false) hnu hcu hpu
  apply h.no_return (by simp) c'''.safe (by
    simp only [occurrences_append, occurrences_single, hcu,hcv]; omega)
  simp only [eval_append, eval_cons, eval_nil, hu, hv, value, Bool.false_eq_true,
    ite_true, ite_false, mul_one]
  let a := s i * x * (s i)⁻¹
  change a * x⁻¹ * s i * x⁻¹ * (s i)⁻¹ * x = 1
  calc
    _ = a * x⁻¹ * a⁻¹ * x := by unfold a; group
    _ = 1 := by rw [← hc.inv_left.eq]; unfold a; group

end Cayley
