import Positioning.Frames.Patch
import Positioning.Words.Extension

/-!
Test a private word on transported raw triples. The two forms are
symmetrised when entering the group. Reconstructing from a rectangular
projection gives a degree-one word family in the observation variables.
-/
namespace Multiplicity.Frames
open Words Matrix Finset
open scoped BigOperators Classical Matrix
noncomputable section

variable {A B I J C N M T : Type} [Fintype B] [DecidableEq B]
  [Fintype N] [DecidableEq N] [Fintype C] [DecidableEq T] {p m L : ℕ} [Fact p.Prime]

def eval (m : ℕ) (u : J → T) (v : J → Triple N (ZMod p)) :
    FreeGroup J →* Space m T N p :=
  FreeGroup.lift fun j => atom m (u j) (sym (ZMod p) N (v j))

omit [Fintype N] [DecidableEq N] in
theorem eval_of (u : J → T) (v : J → Triple N (ZMod p)) (j : J) :
    eval m u v (FreeGroup.of j) = atom m (u j) (sym (ZMod p) N (v j)) :=
  FreeGroup.lift_apply_of

omit [Fintype N] [DecidableEq N] in
theorem eval_mem {u : J → T} {s : Finset T} (h : ∀ j, u j ∈ s)
    (v : J → Triple N (ZMod p)) (w : FreeGroup J) :
    eval m u v w ∈ letters m s N p := by
  induction w using FreeGroup.induction_on with
  | one => rw [map_one]; apply Subgroup.one_mem
  | of j => rw [eval_of]; exact atom_mem (h _) _
  | inv_of j ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
  | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy

def rebuild (U : Matrix N C (ZMod p)) (x : Readout J C → ZMod p) (j : J) :=
  push U (decode (ZMod p) C (fun i => x (j,i)))

omit [Fintype N] [DecidableEq N] in
theorem rebuild_curve (u : J → T) (w : FreeGroup J) (U : Matrix N C (ZMod p)) :
    Curve 1 0 (fun x => eval m u (rebuild U x) w) := by
  induction w using FreeGroup.induction_on with
  | one => simp only [map_one]; exact Curve.one
  | of j =>
    simp only [eval_of]
    apply atom_curve
    intro l
    apply Differences.linear
    intro a b
    have he (j : J) : rebuild U (a+b) j = rebuild U a j + rebuild U b j := by
      unfold rebuild
      rw [show (fun i => (a+b) (j,i)) = (fun i => a (j,i)) + (fun i => b (j,i)) from rfl,
        map_add,map_add]
    simp only [he,map_add]
  | inv_of j ih => simp only [map_inv]; exact ih.inv
  | mul x y hx hy => simp only [map_mul]; exact hx.mul hy

def readout (V : Matrix C N (ZMod p)) (v : J → Triple N (ZMod p)) : Readout J C → ZMod p :=
  fun ji => encode (push V (v ji.1)) ji.2

theorem rebuild_subst (u : J → T) (v : J → Triple N (ZMod p))
    (U : Matrix N C (ZMod p)) (V : Matrix C N (ZMod p)) (w : FreeGroup J) :
    eval m u (rebuild U (readout V v)) w = substMat (U*V) m T (eval m u v w) := by
  suffices hh : eval m u (rebuild U (readout V v)) = (substMat (U*V) m T).comp (eval m u v)
    from DFunLike.congr_fun hh w
  apply FreeGroup.ext_hom
  intro j
  have he : rebuild U (readout V v) j = push (U*V) (v j) :=
    (congrArg (push U) (decode_encode (push V (v j)))).trans (push_mul _ _ _)
  rw [MonoidHom.comp_apply,eval_of,eval_of,he,← push_sym]
  exact (apply_atom _ _ _).symm

end
end Multiplicity.Frames

