import Positioning.Layers.Level

/-!
Between two distinct children use the whole set of translations
taking one to the other. This gives a core-equivariant label with
no choice of an origin or of a coset representative.
-/
namespace Multiplicity.Layers
open scoped Classical
noncomputable section

variable {X Y I D K : Type*}

variable {G : Type*} [Group G] [Group K]


namespace Chain

variable {κ : K →* G} (A : Chain κ) (ρ : G →* Equiv.Perm X)

def dist (r : ℕ) (x y : X) : Set G :=
  {d | d ∈ A.N r ∧ sets ρ d (A.cell ρ (r+1) x) = A.cell ρ (r+1) y}

theorem dist_map {r : ℕ} {x y : X} {d : G} (g : G) (hd : d ∈ A.dist ρ r x y) :
    conj G g d ∈ A.dist ρ r (ρ g x) (ρ g y) := by
  refine ⟨(A.normal r).conj_mem d hd.1 g,?_⟩
  rw [← A.transport,conj_apply,act,act_cancel',act,hd.2,A.transport]

theorem dist_image (r : ℕ) (x y : X) (g : G) :
    sets (conj G) g (A.dist ρ r x y) = A.dist ρ r (ρ g x) (ρ g y) := by
  change conj G g '' _ = _
  ext d
  constructor
  · rintro ⟨d,hd,rfl⟩; exact A.dist_map ρ g hd
  · intro hd
    refine ⟨_,?_,act_cancel (conj G) g d⟩
    simpa only [act_cancel'] using A.dist_map ρ g⁻¹ hd

theorem dist_static {r : ℕ} {x y : X} {d a : G} (ha : a ∈ A.N 0)
    (hd : d ∈ A.dist ρ r x y) : conj G a d ∈ A.dist ρ r x y :=
  ⟨(A.normal r).conj_mem d hd.1 a,(A.commute _ ha hd.1 _).trans hd.2⟩

theorem dist_shift (r : ℕ) (x y : X) {a : G} (ha : a ∈ A.N 0) :
    A.dist ρ r (ρ a x) (ρ a y) = A.dist ρ r x y := by
  rw [← A.dist_image]
  change conj G a '' _ = _
  ext d
  constructor
  · rintro ⟨d,hd,rfl⟩; exact A.dist_static ρ ha hd
  · intro hd
    exact ⟨_,A.dist_static ρ ((A.N 0).inv_mem ha) hd,act_cancel (conj G) a d⟩

theorem dist_moved {r : ℕ} {x y : X} (hp : A.cell ρ r x = A.cell ρ r y)
    (hn : A.cell ρ (r+1) x ≠ A.cell ρ (r+1) y) :
    ¬Fixed ((sets (conj G)).comp κ) (A.dist ρ r x y) := by
  obtain ⟨d,hd,rfl⟩ := (A.related ρ).mp hp
  have hm : d ∈ A.dist ρ r x (ρ d x) := ⟨hd,A.transport _ _ _ _⟩
  intro hf
  apply hn
  rw [← A.transport]
  apply Eq.symm
  apply difference_fixes κ _ (A.rigid d (A.sub r hd))
  intro g
  have h : conj G (κ g) d ∈ A.dist ρ r x (ρ d x) := by
    rw [← hf g]
    exact Set.mem_image_of_mem (conj G (κ g)) hm
  exact h.2.trans hm.2.symm

def onKeys : K →* Equiv.Perm (Set X × Set G) where
  toFun k := (sets ρ (κ k)).prodCongr (sets (conj G) (κ k))
  map_one' := by
    apply Equiv.Perm.ext; rintro ⟨x,y⟩
    simp
  map_mul' := by
    intro g h
    apply Equiv.Perm.ext; rintro ⟨x,y⟩
    simp

def key : ℕ → X × X → Set X × Set G
  | 0, (x,_) => (A.cell ρ 0 x,∅)
  | r+1, (x,y) => (∅,A.dist ρ r x y)

theorem key_moved {r : ℕ} {x y : X} (hx : ¬A.still ρ r x)
    (hp : A.parent ρ r x = A.parent ρ r y) (hn : A.cell ρ r x ≠ A.cell ρ r y) :
    ¬Fixed (onKeys (κ := κ) ρ) (A.key ρ r (x,y)) := by
  intro hf
  cases r with
  | zero => exact hx fun g => congrArg Prod.fst (hf g)
  | succ r => exact A.dist_moved ρ hp hn fun g => congrArg Prod.snd (hf g)

theorem key_map (r : ℕ) (x y : X) {a : G} (ha : a ∈ A.N 0) (k : K) :
    A.key ρ r (ρ (a*κ k) x,ρ (a*κ k) y) = onKeys (κ := κ) ρ k (A.key ρ r (x,y)) := by
  rw [act,act]
  cases r with
  | zero =>
    apply Prod.ext
    · exact (A.shift ρ ha _).trans (A.transport _ _ _ _).symm
    · exact (Set.image_empty _).symm
  | succ r =>
    apply Prod.ext
    · exact (Set.image_empty _).symm
    · exact (A.dist_shift ρ _ _ _ ha).trans (A.dist_image _ _ _ _ _).symm

end Chain

end
end Multiplicity.Layers

