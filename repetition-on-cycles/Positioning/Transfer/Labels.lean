import Positioning.Transfer.Condition

/-! The population carries a label on every pair. The arbitrary label
chosen outside the valid set always has weight zero. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

open Words.Construction MultiplicityAudit.AlphabetCut

variable (e : N ≃ Fin n) (a : Alphabet n p)

def accepts (p : ℕ) [Fact p.Prime] (x : Selection.V N p) := valid (symmetric p e x)

def label (v : Selection.K N p × Selection.V N p) : Label n p :=
  (tag a (symmetric p e v.2),core e v.1)

theorem label_mean (hp : 2 < p) (g : Label n p → ℝ) :
    (𝔼 v, if accepts e p v.2 then g (label e a v) else 0) = fraction n p * 𝔼 i, g i := by
  rw [Cayley.mean_prod,Cayley.mean_prod g,expect_comm (s := (univ : Finset (Alphabet n p))),
    mul_expect]
  refine Fintype.expect_equiv (core (F := ZMod p) e).toEquiv _ _ fun k => ?_
  exact (uniform hp e (fun x => if valid x then g (tag a x,core e k) else 0)).trans
    (conditional a (fun i => g (i,core e k)))

theorem miss_accepts (hp : 2 < p) : Draw.miss (accepts e p) =
    Draw.miss (valid (n := n) (p := p)) := uniform hp e (fun x => Layers.flag (¬valid x))

omit [DecidableEq N] in
theorem image_entry (M : ℕ) (i : Label n p) (x : Selection.V N p) :
    words (2*M) (Label n p) p e (Frames.entry (2*M) i x) =
      single M n p i (symmetric p e x).val := by
  rw [Frames.entry,words,apply_atom,symmetric_val]
  rfl

theorem image_positive (M : ℕ) (v : Selection.K N p × Selection.V N p)
    (hv : accepts e p v.2) :
    full (2*M) (Label n p) p e
      (Script.gen (2*M) (label e a v) v.2 * root (2*M) (Label n p) N p v.1) =
      generator M n p (label e a v) := by
  rw [map_mul,Script.gen,full,embed,root,SemidirectProduct.map_inl,SemidirectProduct.map_inr,
    image_entry]
  apply SemidirectProduct.ext
  · change single M n p (label e a v) (symmetric p e v.2).val * _ =
      single M n p (label e a v) (tag a (symmetric p e v.2)).val
    rw [tag_val a hv]
    simp
  change 1 * core e v.1 = core e v.1
  rw [one_mul]

end
end Multiplicity.Transfer

