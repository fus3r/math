import Positioning.Multiplicity.Exceptional
import Positioning.Multiplicity.Fiber
import Positioning.Multiplicity.Stack

/-!
The two path bounds in the same normalization as the removal induction.
The combinatorial hypotheses are stated on one slot at a time.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {k : ℕ}

def zip (b : Path B k) (j : Path J k) : Path (B × J) k := fun i => (b i,j i)

def pairs (B J : Type*) (k : ℕ) : Path B k × Path J k ≃ Path (B × J) k :=
  (Equiv.arrowProdEquivProdArrow _ (fun _ => B) (fun _ => J)).symm

def Walk.joint (W : Walk G B J) : Channel G (B × J) :=
  ⟨fun i => W.step i.1 i.2, fun i => W.amp i.1 i.2,fun _ => W.bound _ _⟩

theorem Walk.joint_run (W : Walk G B J) (b : Path B k) (j : Path J k) :
    W.joint.route (zip b j) = W.run b j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Channel.route,join,run]
    exact congrArg (W.step (b 0) (j 0) * ·) (ih (fun i => b i.succ) (fun i => j i.succ))

def separated (f : L → Path (B × J) k → ℝ) (l : L) (b : Path B k) (j : Path J k) :=
  f l (zip b j)

def Single (W : Walk G B J) (Y : L → G) (bad : Path (B × J) k → Finset (Fin k))
    (A : Channel.Activity (B × J) L k) : Prop :=
  ∀ l, Y l ≠ 1 → ∀ (r : Path B k) (i j : Path J k),
    W.weight r i ≠ 0 → W.weight r j ≠ 0 →
    transport (W.run r i) (Y l) = transport (W.run r j) (Y l) →
    ∀ t ∈ A univ l (zip r i), t ∉ bad (zip r i) → i t = j t

variable [Fintype B] [Fintype J] [Fintype L]

theorem through_eq (W : Walk G B J) (ρ : Rep G E) (Y : L → G)
    (f : L → Path (B × J) k → ℝ) (c : L → ℝ) (x : E) :
    through ρ Y W.run (separated f) c x = W.joint.out ρ Y f c x := by
  refine avg_congr fun l => congrArg (c l • ·) ?_
  rw [← avg_equiv (pairs B J k) (fun q => f l (zip q.1 q.2) •
    ρ ((W.joint.route (zip q.1 q.2))⁻¹ * Y l) x)
    (fun p => f l p • ρ ((W.joint.route p)⁻¹ * Y l) x) (by intros; rfl), avg_prod]
  simp only [Walk.joint_run,separated]

variable [Nonempty B] [Nonempty J] [Nonempty L]

omit [Fintype B] [Fintype L] [Nonempty B] [Nonempty L] in
theorem dense_bound (W : Walk G B J) (Y : L → G)
    {bad : Path (B × J) k → Finset (Fin k)} {A : Channel.Activity (B × J) L k}
    (hs : Single W Y bad A)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 1 ≤ b^8 * Fintype.card J) :
    Many Y W.run (separated (W.joint.manyPart Y bad A)) ((b^k)^2) := by
  have he := W.joint.many_info Y bad A
  refine many_of_forced _ _ (A := fun l r i => A univ l (zip r i) \ bad (zip r i))
    (fun l r i => W.joint.many_bound _ _ _ l _) ?_
    (fun l r i hi => (he l _ hi).2.2.2.2) hb hb' hm
  intro l r i j hi hj h t ht
  exact hs l (he l _ hi).1 r i j (he l _ hi).2.1 (he l _ hj).2.1 h t
    (mem_sdiff.mp ht).1 (mem_sdiff.mp ht).2

variable {X : Type*}

def cuts (P : Projection B X) (N : ℕ) (p : Path (B × J) k) :=
  (P.trace (fun i => (p i).1 : Path B k)).bad N

omit [Fintype L] [Nonempty L] in
theorem cuts_small (P : Projection B X) {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hP : P.Rare γ) {N : ℕ} (hk : 8*(N+1) ≤ k) :
    (𝔼 p : Path (B × J) k, Channel.errorFlag (cuts P N) p) ≤ (2*γ)^k := by
  rw [← Fintype.expect_equiv (pairs B J k) (fun q => P.exception N q.1)
    (Channel.errorFlag (cuts P N)) (by intros; rfl), Cayley.mean_prod]
  simpa only [Fintype.expect_const] using P.tail hγ hγ' hP hk

namespace Trial
variable [DecidableEq B] [DecidableEq J] (T : Trial B J) (f : Test B J)

theorem path_counts {P : Projection B X} {γ b : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hP : P.Rare γ) (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 1 ≤ b^8 * Fintype.card J)
    {N : ℕ} (hk : 8*(N+1) ≤ k) {σ t : ℝ} (hσ : 0 ≤ σ)
    (ht : 8^k * Channel.overhead (B × J) k σ ≤ t)
    {rev : Equiv.Perm (B × J)} {quiet : T.group → B × J → Prop} {m : ℕ}
    (hU : T.walk.joint.Reversal rev)
    (hp : T.walk.joint.Damped T.rep rev quiet (f.eval T.walk T.old) k (2^m) ((γ^4)^(2^m)*σ))
    {A : Channel.Activity (B × J) T.slots k}
    (hA : T.walk.joint.Predictable (f.eval T.walk T.old) rev quiet A)
    (hi : T.walk.joint.Invisible (f.eval T.walk T.old) (cuts P N) A)
    (hs : Single T.walk (f.eval T.walk T.old) (cuts P N) A) :
    T.Counts (16*γ) b f k t := by
  let Y := f.eval T.walk T.old
  refine ⟨separated (T.walk.joint.fewPart Y (cuts P N) A),
    separated (T.walk.joint.manyPart Y (cuts P N) A),?_,?_,dense_bound _ _ hs hb hb' hm⟩
  · intro l r i
    unfold separated Channel.manyPart
    rw [add_sub_cancel]; rfl
  · intro c hc x hx
    rw [through_eq]
    exact (T.walk.joint.few_bound Y _ _ T.rep (by omega) hγ hγ' hσ hU hp hA hi
      (cuts_small P hγ hγ' hP hk) hc hx).trans (add_le_add_right ht _)

end Trial

end
end Multiplicity

