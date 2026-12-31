import Positioning.Multiplicity.Transport

/-!
The single occurrence lemma in multiplicity.tex §7. We use two
specializations of the free input. Cancelling the common suffix gives
commutation with every generator, hence with the private subgroup.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

open Stack
variable {A : Type*} [DecidableEq A] (dir : B → A × Bool) {k : ℕ}

theorem constant_coordinate {u : Path G k} (y z : G) (t : Fin k)
    {D : Subgroup G} {s : Set G} (hd : D = Subgroup.closure s)
    (h : ∀ a ∈ insert (1:G) s, transport (join (Function.update u t a)) y = z) :
    ∀ a ∈ D, transport a (state y u t) = state y u t := by
  have he (a : G) (ha : a ∈ s) : transport a (state y u t) = state y u t := by
    have hu := compare_letter y (u := Function.update u t a)
      (v := Function.update u t 1) t
      (fun i hi => by rw [Function.update_of_ne hi, Function.update_of_ne hi])
      ((h a (Set.mem_insert_of_mem _ ha)).trans (h 1 (Set.mem_insert _ _)).symm)
    have hz : state y (Function.update u t a) t = state y u t :=
      state_congr y t (fun i hi => Function.update_of_ne hi.ne _ _)
    rwa [hz,Function.update_self,Function.update_self,transport_one] at hu
  intro a ha
  rw [hd] at ha
  induction ha using Subgroup.closure_induction with
  | mem => exact he _ ‹_›
  | one => exact transport_one _
  | mul _ _ _ _ h1 h2 => rw [transport_mul,h1,h2]
  | inv x _ hx => rw [← hx,← transport_mul,mul_inv_cancel,transport_one,hx]

namespace Core
variable {W : Walk G B J} (C : Core W.joint) (N : ℕ) (Y : L → G)

def duplicates : Prop := ∀ b i j, C.shift (b,i) = C.shift (b,j)

theorem private_equal (h : C.duplicates) {b : Path B k} {i j : Path J k} {y : G}
    (he : transport (W.run b i) y = transport (W.run b j) y) :
    transport (join (C.full (zip b i))) y = transport (join (C.full (zip b j))) y := by
  have hh : (fun a => (C.shift (zip b i a) : G)) = fun a => (C.shift (zip b j a) : G) :=
    funext fun a => congrArg Subtype.val (h (b a) (i a) (j a))
  rw [← W.joint_run,← W.joint_run,C.route,C.route,hh,transport_mul,transport_mul] at he
  exact transport_inj _ he

def rotate (p : Path (B × J) k) (s : Path C.K k) : Path G k :=
  fun i => moved (s i) (C.full p i)

def projDir (a : B × J) := dir a.1

/-- Only transformations respecting the projected edge classes are used.
The unique input can be set to zero (group identity) or to a generator. -/
def Freedom (s : B × J → Set G) (k : ℕ) : Prop :=
  ∀ l, Y l ≠ 1 → ∀ (b : Path B k) (i j : Path J k),
    W.weight b i ≠ 0 → W.weight b j ≠ 0 →
    transport (join (C.full (zip b i))) (Y l) = transport (join (C.full (zip b j))) (Y l) →
    ∀ t, i t ≠ j t →
    N < (tail (projDir dir) (zip b i) t).toWord.length →
    (∀ a, sameEdge (projDir dir) (zip b i) t a → t = a) →
    ∀ (g : C.K) (r : Path C.K k),
    (∀ a, (tail (projDir dir) (zip b i) a).toWord.length ≤ N → r a = g) →
    (∀ a d, sameEdge (projDir dir) (zip b i) a d → r a = r d) →
    ∀ v ∈ insert (1:G) (s (b t,i t)),
      transport (join (Function.update (C.rotate (zip b i) r) t v)) (moved g (Y l)) =
      transport (join (C.rotate (zip b j) r)) (moved g (Y l))

theorem rot_eq (p : Path (B × J) k) (ω : Key k → C.K) :
    C.rot (projDir dir) N univ p ω =
      C.rotate p (fun i => ω (key (projDir dir) N univ p i)) := by
  funext i
  simp only [rotate,rot,Core.apply,full,Subgroup.coe_mul,moved_mul]

theorem single (hc : C.duplicates) {s : B × J → Set G}
    (hg : ∀ a, C.H a = Subgroup.closure (s a)) (hf : C.Freedom dir N Y s k) :
    Single W Y (cuts (tree dir) N) (C.activity dir N Y k) := by
  intro l hy b i j hi hj he t ht ht'
  by_contra hn
  have hp : t ∉ (height (projDir dir) (zip b i)).bad N := by
    unfold projDir
    rw [projected_height]
    exact ht'
  have ha := hf _ hy _ _ _ hi hj (C.private_equal hc he) t hn
    (above _ _ hp le_rfl) (fun a h => Stack.single _ _ hp h.1 h.2)
  apply (show t ∉ C.activity dir N Y k univ l (zip b i) from ?_) ht
  rw [activity,Variations.inactive_iff]
  apply (C.inactive (projDir dir) N Y univ l (zip b i) t (b t,i t)).mpr
  intro ω
  rw [C.rot_eq]
  exact constant_coordinate _ _ _ (hg _) (ha (ω none) _
    (fun a h => congrArg ω (key_short _ h)) (fun a d h => congrArg ω (key_full _ _ h)))

end Core

end
end Multiplicity

