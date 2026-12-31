import Positioning.Cayley.Generated
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
Read the Cayley word condition as a statement about every simple cycle in
Mathlib's graph. The labels of inverse traversals coincide, including for
involutions. All analytic input and the construction of the labels are external.
-/
namespace MultiplicityAudit.Graph
open SimpleGraph Cayley
noncomputable section

/-- Count a label once each time the walk traverses an edge of that color. -/
def colors {X I : Type*} {D : SimpleGraph X} (C : D.EdgeLabeling I) :
    {x y : X} → D.Walk x y → List I
  | _, _, .nil => []
  | _, _, .cons h p => C.get _ _ h :: colors C p

def Repetition {X I : Type*} [DecidableEq I] {D : SimpleGraph X}
    (C : D.EdgeLabeling I) (M : ℕ) : Prop :=
  ∀ (x : X) (p : D.Walk x x), p.IsCycle → ∀ i, (colors C p).count i = 0 ∨
    M < (colors C p).count i

section Base
variable {G I : Type*} [Group G]

abbrev graph (s : I → G) := SimpleGraph.mulCayley (Set.range s)

variable {s : I → G} {x y : G}

theorem adj_gen (hd : Directions s) (x : G) (i : I) : (graph s).Adj x (x * s i) := by
  refine (mulCayley_adj' _ _ _).mpr ⟨?_,s i,⟨i,rfl⟩,.inl rfl⟩
  exact fun h => hd.nontrivial i (mul_eq_left.mp h.symm)

theorem adj_value (hd : Directions s) (x : G) (a : Letter I) :
    (graph s).Adj x (x * value s a) := by
  rcases a with ⟨i,_ | _⟩
  · have h := (adj_gen hd (x * (s i)⁻¹) i).symm
    rw [inv_mul_cancel_right] at h
    exact h
  · exact adj_gen hd x i

theorem independent_iff (hd : Directions s) (A : Finset G) :
    Independent (fun i x => x * s i) A ↔ (graph s).IsIndepSet A := by
  rw [isIndepSet_iff]
  constructor
  · intro h x hx y hy _ hxy
    obtain ⟨_,_,⟨i,rfl⟩,he⟩ := (mulCayley_adj' _ _ _).mp hxy
    rcases he with e | e
    · exact h i x hx (by change x * s i ∈ A; rw [e]; exact hy)
    · exact h i y hy (by change y * s i ∈ A; rw [← e]; exact hx)
  · intro h i x hx hy
    exact h hx hy (adj_gen hd x i).ne (adj_gen hd x i)

theorem connected (hd : Directions s) (hs : Subgroup.closure (Set.range s) = ⊤) :
    (graph s).Connected := by
  have aux (g : G) (hg : g ∈ Subgroup.closure (Set.range s)) :
      ∀ a : G, (graph s).Reachable a (a * g) := by
    induction hg using Subgroup.closure_induction_left with
    | one => exact fun a => by rw [mul_one]
    | mul_left z hz y _ ih =>
      obtain ⟨i,rfl⟩ := hz
      intro a
      rw [← mul_assoc]
      exact (adj_gen hd a i).reachable.trans (ih _)
    | inv_mul_cancel z hz y _ ih =>
      obtain ⟨i,rfl⟩ := hz
      intro a
      rw [← mul_assoc]
      exact (adj_value hd a (i,false)).reachable.trans (ih _)
  constructor
  intro a b
  simpa only [mul_inv_cancel_left] using aux (a⁻¹ * b) (by rw [hs]; trivial) a

theorem exists_letter (h : (graph s).Adj x y) : ∃ a : Letter I, x * value s a = y := by
  obtain ⟨_,_,⟨i,rfl⟩,he⟩ := (mulCayley_adj' _ _ _).mp h
  rcases he with e | e
  · exact ⟨(i,true),e⟩
  · exact ⟨(i,false),mul_inv_eq_iff_eq_mul.mpr e⟩

def read (h : (graph s).Adj x y) : Letter I := (exists_letter h).choose

theorem read_spec (h : (graph s).Adj x y) : x * value s (read h) = y :=
  (exists_letter h).choose_spec

theorem read_symm (hd : Directions s) (h : (graph s).Adj x y) :
    (read h.symm).1 = (read h).1 := by
  apply hd.separate
  apply mul_left_cancel (a := y)
  rw [← mul_assoc, read_spec, read_spec, mul_one]

def color (hd : Directions s) : (graph s).EdgeLabeling I :=
  EdgeLabeling.mk (fun _ _ h => (read h).1) (fun _ _ h => read_symm hd h)

theorem get_color (hd : Directions s) (h : (graph s).Adj x y) {a : Letter I}
    (ha : x * value s a = y) : (color hd).get x y h = a.1 := by
  change (read h).1 = a.1
  rw [← read_symm hd h]
  apply hd.separate
  apply mul_left_cancel (a := y)
  rw [← mul_assoc, read_spec, ha, mul_one]

/-- Every graph walk admits a reading as an oriented word. -/
def labels {s : I → G} : {x y : G} → (graph s).Walk x y → Word I
  | _, _, .nil => []
  | _, _, .cons h p => read h :: labels p

theorem length_labels (p : (graph s).Walk x y) : (labels p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [labels,List.length_cons,Walk.length_cons,ih]

theorem colors_labels (hd : Directions s) (p : (graph s).Walk x y) :
    colors (color hd) p = (labels p).map Prod.fst := by
  induction p with
  | nil => rfl
  | cons h p ih => rw [colors, labels, List.map_cons, ih]; rfl

theorem vertex (p : (graph s).Walk x y) (i : ℕ) :
    p.getVert i = x * eval s ((labels p).take i) := by
  induction p generalizing i with
  | nil => simp [labels]
  | cons h p ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [Walk.getVert_cons_succ, ih, labels, List.take_succ_cons, eval_cons, ← mul_assoc,
        read_spec]

theorem of_cycle (p : (graph s).Walk x x) (hp : p.IsCycle) :
    Cayley.Cycle s (labels p) := by
  apply (cycle_iff s _).mpr
  refine ⟨by rw [length_labels]; exact (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2, ?_, ?_⟩
  · have h := vertex p (labels p).length
    rw [List.take_length, length_labels, Walk.getVert_length] at h
    exact mul_eq_left.mp h.symm
  · intro i j hij hj he
    rw [length_labels] at hj
    have eq : p.getVert i = p.getVert j := by rw [vertex, vertex, he]
    exact hij.ne (hp.getVert_injOn' (by change i ≤ _; omega) (by change j ≤ _; omega) eq)

/-- The converse reading is existential, since one can choose either sign for an
involutive direction. The list of edge colors is independent of that choice. -/
theorem exists_walk (hd : Directions s) (w : Word I) (x y : G) (he : x * eval s w = y) :
    ∃ p : (graph s).Walk x y, p.length = w.length ∧
      colors (color hd) p = w.map Prod.fst ∧
      ∀ i, p.getVert i = x * eval s (w.take i) := by
  induction w generalizing x with
  | nil =>
    rw [eval_nil, mul_one] at he
    subst y
    exact ⟨.nil, rfl, rfl, fun i => by simp⟩
  | cons a t ih =>
    rw [eval_cons, ← mul_assoc] at he
    obtain ⟨p,hp,hc,hv⟩ := ih _ he
    refine ⟨.cons (adj_value hd x a) p, ?_, ?_, ?_⟩
    · rw [Walk.length_cons, hp, List.length_cons]
    · rw [colors, hc, List.map_cons, get_color hd _ (a := a) rfl]
    · intro i
      cases i with
      | zero => simp
      | succ i =>
        rw [Walk.getVert_cons_succ, hv, List.take_succ_cons, eval_cons, mul_assoc]

omit [Group G] in
theorem cycle_of_inj {D : SimpleGraph G} (p : D.Walk x x) (h3 : 3 ≤ p.length)
    (hinj : ∀ i j, i < j → j < p.length → p.getVert i ≠ p.getVert j) : p.IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_,h3⟩
  apply (Walk.IsPath.getVert_injOn_iff _).mp
  have aux (i j : ℕ) (hij : i < j) (hj : j ≤ p.length - 1) :
      p.getVert (i+1) ≠ p.getVert (j+1) := by
    by_cases h : j + 1 = p.length
    · rw [h, Walk.getVert_length]
      intro he
      exact hinj 0 (i+1) (by omega) (by omega) (by rw [Walk.getVert_zero, he])
    · exact hinj _ _ (by omega) (by omega)
  intro i hi j hj he
  change i ≤ p.tail.length at hi
  change j ≤ p.tail.length at hj
  rw [Walk.length_tail] at hi hj
  rw [Walk.getVert_tail, Walk.getVert_tail] at he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (aux i j hij hj he).elim
  · exact hij
  · exact (aux j i hij hi he.symm).elim

theorem to_cycle (hd : Directions s) (w : Word I) (hw : Cayley.Cycle s w) (x : G) :
    ∃ p : (graph s).Walk x x, p.IsCycle ∧ colors (color hd) p = w.map Prod.fst := by
  obtain ⟨h3,he,hinj⟩ := (cycle_iff s w).mp hw
  obtain ⟨p,hp,hc,hv⟩ := exists_walk hd w x x (by rw [he, mul_one])
  refine ⟨p, cycle_of_inj p (hp.symm ▸ h3) ?_, hc⟩
  intro i j hij hj heq
  rw [hp] at hj
  rw [hv, hv] at heq
  exact hinj i j hij hj (mul_left_cancel heq)

theorem minimal_graph [DecidableEq I] (hd : Directions s) (M : ℕ) :
    Minimal M s ↔ Repetition (color hd) M := by
  constructor
  · intro hm x p hp i
    rw [colors_labels]
    exact (minimal_iff s M).mp hm |>.2 _ ((cycle_iff s _).mp (of_cycle p hp)) i
  · intro hr
    refine ⟨hd, ?_⟩
    intro w hw i hi
    obtain ⟨p,hp,hc⟩ := to_cycle hd w hw 1
    have h := hr 1 p hp i
    rw [hc] at h
    exact h.resolve_left (Nat.ne_of_gt hi)

theorem label_iff (hd : Directions s) (hinv : ∀ i, (s i)⁻¹ = s i) (i : I) (x y : G) :
    ((color hd).labelGraph i).Adj x y ↔ x * s i = y := by
  rw [EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨h,hh⟩
    change (read h).1 = i at hh
    have hs := read_spec h
    unfold value at hs
    simp only [hh, hinv, ite_self] at hs
    exact hs
  · intro h
    subst y
    exact ⟨adj_gen hd x i, get_color hd _ (a := (i,true)) rfl⟩

/-- Each color class is a perfect matching as a Mathlib subgraph. -/
theorem matching (hd : Directions s) (hinv : ∀ i, (s i)⁻¹ = s i) (i : I) :
    (SimpleGraph.toSubgraph ((color hd).labelGraph i) (color hd).labelGraph_le).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  exact ⟨x * s i, (label_iff hd hinv _ _ _).mpr rfl,
    fun y hy => ((label_iff hd hinv _ x y).mp hy).symm⟩

theorem proper (hd : Directions s) (hinv : ∀ i, (s i)⁻¹ = s i)
    {z : G} (h : (graph s).Adj x y) (h' : (graph s).Adj x z)
    (hne : y ≠ z) : (color hd).get x y h ≠ (color hd).get x z h' := by
  intro hi
  have hy := (label_iff hd hinv ((color hd).get x y h) x y).mp
    ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨h,rfl⟩)
  have hz := (label_iff hd hinv ((color hd).get x y h) x z).mp
    ((EdgeLabeling.labelGraph_adj _ _).mpr ⟨h',hi.symm⟩)
  exact hne (hy.symm.trans hz)

variable [Fintype G]

theorem indep_lt (hd : Directions s) {η : ℝ}
    (h : ∀ A : Finset G, Independent (fun i x => x * s i) A →
      (A.card : ℝ) < η * Fintype.card G) :
    ((graph s).indepNum : ℝ) < η * Fintype.card G := by
  obtain ⟨A,hA⟩ := exists_isNIndepSet_indepNum (G := graph s)
  rw [← hA.card_eq]
  exact h A ((independent_iff hd A).mpr hA.isIndepSet)

theorem chromatic_ge (hd : Directions s) {k : ℕ} (hk : 0 < k)
    (h : ∀ A : Finset G, Independent (fun i x => x * s i) A →
      (A.card : ℝ) < (k : ℝ)⁻¹ * Fintype.card G) :
    (k : ℕ∞) ≤ (graph s).chromaticNumber := by
  apply le_chromaticNumber_iff_coloring.mpr
  intro m C
  have hc := Cayley.chromatic (step := fun i x => x * s i) (θ := (k : ℝ)⁻¹)
    (fun x => C x) (fun i x => C.valid (adj_gen hd x i))
    (fun A hA => (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) <
      Fintype.card G)).mpr (h A hA).le)
  rw [Fintype.card_fin, ← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hk), one_mul] at hc
  exact_mod_cast hc

end Base

section Application

variable {G Y K V : Type*} [Group G] [Group K] [Fintype G]
  [Fintype Y] [Nonempty Y] [Fintype K] [Fintype V] [Nonempty V] [DecidableEq (V × K)]

/-- Direct reading of the conditional bound on the generated subgroup as the
independence and edge-label assertions for Mathlib's undirected Cayley graph. -/
theorem finite_graph (s : V × K → G) [Fintype (Subgroup.closure (Set.range s))]
    (e : G ≃ Y × K) (Q : V × K → Resampler (Y × K))
    {M : ℕ} (hm : Minimal M s)
    {δ η : ℝ} (hd : 0 ≤ δ) (hη : 0 < η) (hsmall : δ < η ^ 3)
    (comp : Compares (stepIn e s) Q (fun i z => (z.1, z.2 * i.2)) δ) :
    (graph (inGenerated s)).Connected ∧
    Repetition (color (restrict_minimal s hm).toDirections) M ∧
    ((graph (inGenerated s)).indepNum : ℝ) <
      η * Fintype.card (Subgroup.closure (Set.range s)) := by
  obtain ⟨hg,hm',h⟩ := finite_conclusion s e Q hm hd hη hsmall comp
  exact ⟨connected hm'.toDirections hg, (minimal_graph hm'.toDirections M).mp hm',
    indep_lt hm'.toDirections h⟩
end Application

end
end MultiplicityAudit.Graph
