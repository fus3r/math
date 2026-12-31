import Positioning.Cayley.SimpleGraph

/-! The symmetric signed average agrees with uniform simple-graph
adjacency both for an alphabet of involutions and for an alphabet
with disjoint oriented steps. -/
namespace Multiplicity.Adjacency
open Finset Cayley MultiplicityAudit
open scoped BigOperators Classical
noncomputable section


variable {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]


def neighbors {X : Type} [Fintype X] (D : SimpleGraph X) (x : X) (f : X → ℝ) :=
  𝔼 y : D.neighborSet x, f y

def spectrum {X : Type} [Fintype X] (D : SimpleGraph X) : Set ℝ :=
  {a | ∃ f : X → ℝ, f ≠ 0 ∧ ∀ x, neighbors D x f = a * f x}

theorem neighbors_eq {X J : Type} [Fintype X] [Fintype J] (D : SimpleGraph X) (x : X)
    (t : J → D.neighborSet x) (ht : Function.Bijective t) (f : X → ℝ) :
    (𝔼 i, f (t i)) = neighbors D x f :=
  Fintype.expect_equiv (Equiv.ofBijective t ht) (fun i => f (t i)) (fun y => f y.val)
    (fun _ => rfl)

variable {s : I → G} (hd : Directions s)
include hd

omit [Fintype G] [Fintype I] [Nonempty I] in
theorem same_label (a b : Letter I) (hab : Cayley.value s a = Cayley.value s b) : a.1 = b.1 := by
  refine hd.separate a (b.1,!b.2) ?_
  rw [hab]
  rcases b with ⟨i,_ | _⟩ <;> simp [Cayley.value]

omit [Fintype G] [Fintype I] [Nonempty I] in
theorem distinct (h : ∀ i, s i ≠ (s i)⁻¹) : Function.Injective (Cayley.value s) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have hh : i = j := same_label hd _ _ he
  subst j
  cases b <;> cases c
  · rfl
  · exact (h i he.symm).elim
  · exact (h i he).elim
  rfl

omit [Nonempty I] in
theorem oriented (h : ∀ i, s i ≠ (s i)⁻¹) (x : G) (f : G → ℝ) :
    (𝔼 a : Letter I, f (x * Cayley.value s a)) = neighbors (Graph.graph s) x f := by
  let t (a : Letter I) : (Graph.graph s).neighborSet x := ⟨_,Graph.adj_value hd x a⟩
  have ht : Function.Bijective t := by
    refine ⟨fun i j he => distinct hd h (mul_left_cancel (congrArg Subtype.val he)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨a,ha⟩ := Graph.exists_letter (show (Graph.graph s).Adj x y from hy)
    exact ⟨a,Subtype.ext ha⟩
  exact neighbors_eq (Graph.graph s) x t ht f

omit [Nonempty I] in
theorem involutions (h : ∀ i, s i = (s i)⁻¹) (x : G) (f : G → ℝ) :
    (𝔼 a : Letter I, f (x * Cayley.value s a)) = neighbors (Graph.graph s) x f := by
  let t (i : I) : (Graph.graph s).neighborSet x := ⟨_,Graph.adj_gen hd x i⟩
  have he (i : I) (b : Bool) : Cayley.value s (i,b) = s i := by
    cases b
    · exact (h i).symm
    rfl
  have ht : Function.Bijective t := by
    refine ⟨fun i j hj => same_label hd (i,true) (j,true)
      (mul_left_cancel (congrArg Subtype.val hj)),?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨⟨i,b⟩,ha⟩ := Graph.exists_letter (show (Graph.graph s).Adj x y from hy)
    rw [he] at ha
    exact ⟨i,Subtype.ext ha⟩
  rw [Cayley.mean_prod]
  simp only [he,Fintype.expect_const]
  exact neighbors_eq (Graph.graph s) x t ht f

end
end Multiplicity.Adjacency




