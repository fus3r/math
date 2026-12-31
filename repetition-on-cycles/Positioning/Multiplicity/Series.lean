import Positioning.Multiplicity.Walk

/-!
Test templates and their termination. Only the sample and *one slot*
have to lie in the same private filtration. No nilpotence bound for a
group containing all the slots is needed.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

/-- A formal test is independent of the dimension, characteristic and
number of slots. A comparison uses a common base path twice. -/
inductive Test (B J : Type*) where
  | start
  | compare (prev : Test B J) {k : ℕ} (b : Path B k) (i j : Path J k)

namespace Test

def depth : Test B J → ℕ
  | start => 0
  | compare f _ _ _ => f.depth + 1

variable (W : Walk G B J)

def right : Test B J → G
  | start => 1
  | compare f b i j => nextWord (right f) (W.run b i) (W.run b j)

def eval (Y : L → G) : Test B J → L → G
  | start => Y
  | compare f b i j => fun l => nextTest (f.right W) (W.run b i) (W.run b j) (eval Y f l)

end Test

def Preserves (D : Subgroup G) (s : G) : Prop := ∀ y, transport s y ∈ D ↔ y ∈ D

namespace Preserves
variable {D : Subgroup G} {s t : G}

theorem one (D : Subgroup G) : Preserves D 1 := by intro y; simp [transport]

theorem mul (hs : Preserves D s) (ht : Preserves D t) : Preserves D (s*t) := by
  intro y
  rw [show transport (s*t) y = transport t (transport s y) by unfold transport; group,
    ht _, hs _]

theorem inv (hs : Preserves D s) : Preserves D s⁻¹ := by
  intro y
  have he := hs (transport s⁻¹ y)
  simpa only [show transport s (transport s⁻¹ y) = y by unfold transport; group] using he.symm

theorem conjugate (hs : Preserves D s) {y : G} (hy : y ∈ D) : s * y * s⁻¹ ∈ D := by
  simpa [transport] using (hs.inv y).mpr hy

theorem run (W : Walk G B J) (h : ∀ b j, Preserves D (W.step b j)) {k : ℕ}
    (b : Path B k) (j : Path J k) : Preserves D (W.run b j) := by
  induction k with
  | zero => exact one D
  | succ k ih =>
    rw [Walk.run]
    exact (h _ _).mul (ih _ _)

theorem right (W : Walk G B J) (h : ∀ b j, Preserves D (W.step b j)) (f : Test B J) :
    Preserves D (f.right W) := by
  induction f with
  | start => exact one D
  | compare f b i j ih =>
    rw [Test.right, nextWord]
    exact ((ih.inv.mul (run W h b i)).mul (run W h b j).inv).mul ih

end Preserves

/-- Each layer starts at order one, so layer zero is the entire local
private subgroup. The index h is uniform in the number of slots. -/
structure Series (W : Walk G B J) (Y : L → G) (h : ℕ) where
  layer : L → ℕ → Subgroup G
  stable : ∀ l r b j, Preserves (layer l r) (W.step b j)
  start : ∀ l, Y l ∈ layer l 0
  duplicates : ∀ l b i j, W.step b i * (W.step b j)⁻¹ ∈ layer l 0
  central : ∀ l r, ∀ x ∈ layer l r, ∀ y ∈ layer l 0,
    x⁻¹ * y * x * y⁻¹ ∈ layer l (r+1)
  ends : ∀ l r, h ≤ r → layer l r = ⊥

namespace Series
variable {W : Walk G B J} {Y : L → G} {h : ℕ} (S : Series W Y h)

theorem difference (l : L) {k : ℕ} (b : Path B k) (i j : Path J k) :
    W.run b i * (W.run b j)⁻¹ ∈ S.layer l 0 := by
  induction k with
  | zero => simp [Walk.run]
  | succ k ih =>
    let s := W.step (b 0) (i 0)
    let t := W.step (b 0) (j 0)
    let a := W.run (fun p => b p.succ) (fun p => i p.succ)
    let d := W.run (fun p => b p.succ) (fun p => j p.succ)
    have he : a*d⁻¹ ∈ S.layer l 0 := ih _ _ _
    have hs : Preserves (S.layer l 0) s := S.stable _ _ _ _
    rw [Walk.run, Walk.run]
    change s * a * (t * d)⁻¹ ∈ _
    rw [show s * a * (t * d)⁻¹ = s * (a*d⁻¹) * s⁻¹ * (s*t⁻¹) by group]
    exact (S.layer l 0).mul_mem (hs.conjugate he) (S.duplicates _ _ _ _)

theorem order (f : Test B J) (l : L) : f.eval W Y l ∈ S.layer l f.depth := by
  induction f with
  | start => exact S.start l
  | compare f b i j ih =>
    have he := S.central l f.depth _ ih _ (S.difference l b i j)
    exact (Preserves.right W (S.stable l (f.depth+1)) f _).mpr he

include S in
theorem terminate (f : Test B J) (hf : h ≤ f.depth) (l : L) : f.eval W Y l = 1 := by
  have he := S.order f l
  rwa [S.ends l _ hf, Subgroup.mem_bot] at he

end Series

end
end Multiplicity

