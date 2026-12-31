import Positioning.Ultra.Quiet
import Positioning.Ultra.Inner
import Positioning.Multiplicity.Pointwise

/-! Transfer of finite vector expressions between the finite invariant
spaces and a closed exact summand in the prime limit. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G : ℕ → Type} [∀ i, Group (G i)] {I J L : Type}
variable {B : Type} {k : ℕ}
variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {π : ∀ i, Rep (G i) (E i)} {ρ : Rep (Product G) X}

structure Bridge (π : ∀ i, Rep (G i) (E i)) (ρ : Rep (Product G) X) where
  rel : (∀ i, E i) → X → Prop
  congr : ∀ {f g x}, rel f x → (∀ᶠ i in along, f i = g i) → rel g x
  norm : ∀ {f x}, rel f x → Tendsto (fun i => ‖f i‖) along (𝓝 ‖x‖)
  unit : ∀ x : X, ‖x‖ ≤ 1 → ∃ f, rel f x ∧ ∀ i, ‖f i‖ ≤ 1
  zero : rel 0 0
  add : ∀ {f g x y}, rel f x → rel g y → rel (fun i => f i + g i) (x+y)
  smul : ∀ {f x} (c : ℝ), rel f x → rel (fun i => c • f i) (c • x)
  act : ∀ {f x} (a : ∀ i, G i), rel f x → rel (fun i => π i (a i) (f i)) (ρ (push a) x)

namespace Bridge
variable (R : Bridge π ρ) (W : Bundle G B J L)

theorem sum (s : Finset I) {u : I → ∀ i, E i} {v : I → X} (h : ∀ t ∈ s, R.rel (u t) (v t)) :
    R.rel (fun i => ∑ t ∈ s, u t i) (∑ t ∈ s, v t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact R.zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact R.add (h a (mem_insert_self _ _)) (ih fun t ht => h t (mem_insert_of_mem ht))

theorem means [Fintype I] {u : I → ∀ i, E i} {v : I → X} (h : ∀ t, R.rel (u t) (v t)) :
    R.rel (fun i => avg fun t => u t i) (avg v) :=
  R.smul _ (R.sum univ fun t _ => h t)

variable {x : X} {f : ∀ i, E i}

theorem orbit_lift [Fintype L] (Y : ∀ i, L → G i) (a : ∀ i, G i) (c : L → ℝ)
    (hx : R.rel f x) :
    R.rel (fun i => π i (a i)⁻¹ (orbit (π i) (Y i) c (f i)))
      (ρ (push a)⁻¹ (orbit ρ (pushed Y) c x)) := by
  rw [push_inv]
  apply R.act
  exact R.means (fun l => R.smul (c l) (R.act (fun i => Y i l) hx))

variable [Fintype B] [Fintype J] [DecidableEq B] [DecidableEq J]

theorem restricted (s : Finset (B × J)) (hx : R.rel f x) :
    R.rel (fun i => ((W.walk i).joint.restrict s).op (π i) (f i))
      ((W.joint.joint.restrict s).op ρ x) := by
  unfold Channel.op
  refine R.means ?_
  intro j
  let a i := (W.walk i).joint.step j
  have he : (W.joint.joint.restrict s).step j = push a := rfl
  rw [he,push_inv]
  refine R.congr (R.smul _ (R.act _ hx)) ?_
  filter_upwards [W.amps] with i hi
  simp only [Channel.restrict,Walk.joint,hi,Bundle.joint,a]

theorem powers (s : Finset (B × J)) (hx : R.rel f x) (n : ℕ) :
    R.rel (fun i => (((W.walk i).joint.restrict s).op (π i))^[n] (f i))
      (((W.joint.joint.restrict s).op ρ)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact R.restricted W s ih

end Bridge

end
end Multiplicity.Ultra

