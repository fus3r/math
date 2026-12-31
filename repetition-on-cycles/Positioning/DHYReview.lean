import Positioning.DHY
import Positioning.Transfer.Uniform

/-!
The two Davies–Hatzel–Yepremyan conjectures, deduced from the graph theorems
in `Positioning.DHY`. The two conclusions mention only Lean and Mathlib
objects. The first uses lists of group elements rather than an indexed
alphabet. The second counts labels on the list of unordered edges of an
actual Mathlib cycle.
-/

namespace DHYReview
open List Cayley MultiplicityAudit
open scoped Classical

private theorem liftLetters {G I : Type} [Group G] (s : I → G) (w : List G)
    (hw : ∀ x ∈ w, x ∈ Set.range s ∨ x⁻¹ ∈ Set.range s) :
    ∃ u : Word I, u.map (value s) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons x w ih =>
    obtain ⟨u, hu⟩ := ih (fun y hy => hw y (by simp [hy]))
    rcases hw x (by simp) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨(i,true) :: u, by simp [value, hi, hu]⟩
    · exact ⟨(i,false) :: u, by simp [value, hi, hu]⟩

private theorem countBoth {G I : Type} [Group G] [DecidableEq I] {s : I → G}
    (hd : Directions s) (w : Word I) (i : I) :
    (w.map (value s)).countP (fun x => decide (x = s i ∨ x = (s i)⁻¹)) = occurrences i w := by
  have lab (a : Letter I) : value s a = s i ∨ value s a = (s i)⁻¹ ↔ a.1 = i := by
    constructor
    · rintro (h|h)
      · exact hd.separate a (i,false) (by rw [h]; simp [value])
      · exact hd.separate a (i,true) (by rw [h]; simp [value])
    · rcases a with ⟨j,b⟩
      change j = i → _
      rintro rfl
      cases b <;> simp [value]
  simp only [occurrences, count_eq_countP, countP_map]
  apply congrArg (fun f => w.countP f)
  funext a
  apply Bool.eq_iff_iff.mpr
  simp [Function.comp, lab]

/-- Davies, Hatzel and Yepremyan, arXiv:2608.06254v2, Conjecture 2.
The backtrack and both orientations are treated explicitly. The test on
proper infixes starts at length two as in the original definition. -/
theorem conjecture2 (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Set G),
      1 ∉ S ∧ Subgroup.closure S = ⊤ ∧ (∀ T : Set G, T ⊂ S → Subgroup.closure T ≠ ⊤) ∧
      (SimpleGraph.mulCayley S).Connected ∧
      (k : ℕ∞) ≤ (SimpleGraph.mulCayley S).chromaticNumber ∧
      ((SimpleGraph.mulCayley S).indepNum : ℝ) < η * Fintype.card G ∧
      ∀ w : List G, (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) → w.prod = 1 →
        (∀ x : G, w ≠ [x, x⁻¹]) →
        (∀ v : List G, v <:+: w → 2 ≤ v.length → v.length < w.length → v.prod ≠ 1) →
        ∀ g ∈ S, let n := w.countP (fun x => decide (x = g ∨ x = g⁻¹))
                 n = 0 ∨ m < n := by
  obtain ⟨G, _, _, I, _, _, s, _, gen, minimal, conn, indep, chrom⟩ :=
    Multiplicity.DHY.cayley m k hm hk η hη
  refine ⟨G, inferInstance, inferInstance, Set.range s, ?_, gen,
    ((minimal_one_iff minimal.toDirections gen).mp (minimal.weaken hm)).2,
    conn, chrom, indep, ?_⟩
  · rintro ⟨i, hi⟩
    exact minimal.nontrivial i hi
  intro w hw hprod hproper hmin g hg
  obtain ⟨i,rfl⟩ := hg
  by_cases hempty : w = []
  · simp [hempty]
  have hlen : 3 ≤ w.length := by
    match w with
    | [] => exact (hempty rfl).elim
    | [x] =>
      have hx : x = 1 := by simpa using hprod
      rcases hw x (by simp) with ⟨j,hj⟩ | ⟨j,hj⟩
      · exact (minimal.nontrivial j (hj.trans hx)).elim
      · exact (minimal.nontrivial j (by simp [hj,hx])).elim
    | [x,y] =>
      have hy : y = x⁻¹ := by
        apply mul_left_cancel (a := x)
        rw [mul_inv_cancel]
        simpa using hprod
      exact (hproper x (by rw [hy])).elim
    | _ :: _ :: _ :: _ => simp
  obtain ⟨u,rfl⟩ := liftLetters s w hw
  have hc : Cycle s u := by
    refine ⟨by simpa using hlen, hprod, ?_⟩
    intro v hv hne he
    by_cases h : 2 ≤ v.length
    · apply hv.eq_of_length_le
      by_contra! hlt
      exact hmin _ (hv.map (value s)) (by simpa using h) (by simpa using hlt) he
    · cases v with
      | nil => exact (hne rfl).elim
      | cons a t =>
        have ht : t = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [List.length_cons] at h
          omega
        subst t
        have ha : value s a = 1 := by simpa using he
        cases a with
        | mk j b =>
          cases b <;> simp [value, minimal.nontrivial j] at ha
  dsimp only
  rw [countBoth minimal.toDirections]
  exact or_iff_not_imp_left.mpr fun hn => minimal.repeats u hc i (Nat.pos_of_ne_zero hn)

private theorem edgeList {V I : Type} {D : SimpleGraph V} (C : D.EdgeLabeling I)
    {x y : V} (w : D.Walk x y) :
    w.edges.pmap (fun e h => C ⟨e,h⟩) (fun _ h => w.edges_subset_edgeSet h) =
      Graph.colors C w := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.pmap_cons, Graph.colors]
    congr 1

/-- Davies, Hatzel and Yepremyan, arXiv:2410.05199v1, Conjecture 10. -/
theorem conjecture10 (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (η : ℝ) (hη : 0 < η) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (I : Type) (_ : Fintype I)
      (_ : DecidableEq I) (D : SimpleGraph V) (C : D.EdgeLabeling I),
      (k : ℕ∞) ≤ D.chromaticNumber ∧ (D.indepNum : ℝ) < η * Fintype.card V ∧
      (∀ (x y z : V) (h : D.Adj x y) (h' : D.Adj x z), y ≠ z →
        C.get x y h ≠ C.get x z h') ∧
      ∀ (x : V) (w : D.Walk x x), w.IsCycle → ∀ i : I,
        let n := (w.edges.pmap (fun e h => C ⟨e,h⟩) (fun _ h => w.edges_subset_edgeSet h)).count i
        ¬ (1 ≤ n ∧ n ≤ m) := by
  obtain ⟨V, _, _, I, _, _, D, C, proper, rep, indep, chrom⟩ :=
    Multiplicity.DHY.proper m k hm hk η hη
  refine ⟨V, inferInstance, inferInstance, I, inferInstance, inferInstance, D, C,
    chrom, indep, proper, ?_⟩
  intro x w hw i
  dsimp only
  rw [edgeList]
  rcases rep x w hw i with he|he <;> omega

end DHYReview
