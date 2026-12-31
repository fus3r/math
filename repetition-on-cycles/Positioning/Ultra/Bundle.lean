import Positioning.Ultra.Group
import Positioning.Multiplicity.Summand

/-! A sequence of walks on a fixed alphabet. Step amplitudes are
eventually constant in this application, including deleted letters. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}

theorem push_mul (a b : ∀ i, G i) : push a * push b = push (fun i => a i * b i) :=
  (map_mul push a b).symm

theorem push_inv (a : ∀ i, G i) : (push a)⁻¹ = push (fun i => (a i)⁻¹) :=
  (map_inv push a).symm

theorem push_transport (a b : ∀ i, G i) :
    transport (push a) (push b) = push (fun i => transport (a i) (b i)) := by
  rw [transport,push_inv,push_mul,push_mul]; rfl

theorem push_moved (a b : ∀ i, G i) :
    moved (push a) (push b) = push (fun i => moved (a i) (b i)) := by
  rw [moved,push_inv,push_mul,push_mul]; rfl

structure Bundle (G : ℕ → Type) [∀ i, Group (G i)] (B J L : Type) where
  walk : ∀ i, Walk (G i) B J
  old : ∀ i, L → G i
  amp : B → J → ℝ
  amps : ∀ᶠ i in along, ∀ b j, (walk i).amp b j = amp b j

namespace Bundle
variable (W : Bundle G B J L)

def joint : Walk (Product G) B J where
  step b j := push fun i => (W.walk i).step b j
  amp := W.amp
  bound b j := by
    obtain ⟨i,hi⟩ := W.amps.exists
    rw [← hi b j]
    exact (W.walk i).bound _ _

def tests (l : L) : Product G := push fun i => W.old i l

theorem step (b : B) (j : J) :
    W.joint.step b j = push fun i => (W.walk i).step b j := rfl

theorem run (p : Path B k) (v : Path J k) :
    W.joint.run p v = push fun i => (W.walk i).run p v := by
  induction k with
  | zero => exact (map_one push).symm
  | succ k ih => rw [Walk.run,step,ih,push_mul]; rfl

theorem weight (p : Path B k) (v : Path J k) :
    ∀ᶠ i in along, (W.walk i).weight p v = W.joint.weight p v := by
  filter_upwards [W.amps] with i hi
  exact prod_congr rfl fun _ _ => hi _ _

theorem right (f : Test B J) : f.right W.joint = push fun i => f.right (W.walk i) := by
  induction f with
  | start => exact (map_one push).symm
  | compare f p j u ih =>
    rw [Test.right,nextWord,ih,W.run,W.run,push_inv,push_inv,push_mul,push_mul,push_mul]; rfl

theorem eval (f : Test B J) (l : L) :
    f.eval W.joint W.tests l = push fun i => f.eval (W.walk i) (W.old i) l := by
  induction f with
  | start => rfl
  | compare f p j u ih =>
    simp only [Test.eval,nextTest,ih,W.run,W.right,push_inv,push_mul]

theorem reversal (rev : Equiv.Perm (B × J))
    (hr : ∀ i, (W.walk i).joint.Reversal rev) : W.joint.joint.Reversal rev := by
  constructor
  · intro j hj
    change W.amp j.1 j.2 ≠ 0 at hj
    change push _ = (push _)⁻¹
    rw [push_inv,push_eq]
    filter_upwards [W.amps] with i hi
    exact (hr i).inv j (by change (W.walk i).amp _ _ ≠ 0; rwa [hi])
  · intro j
    obtain ⟨i,hi⟩ := W.amps.exists
    change W.amp _ _ = W.amp _ _
    rw [← hi,← hi]
    exact (hr i).equal j

end Bundle

end
end Multiplicity.Ultra

