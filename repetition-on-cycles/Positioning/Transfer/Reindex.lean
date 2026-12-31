import Positioning.Selection.Population
import Positioning.Words.PrivateGroup

/-! Transporting both the private words and the action of the core
along a bijection of coordinates. -/
namespace Multiplicity.Transfer
open Finset Words Models
open Frames (push inc sym)
open scoped BigOperators Classical Matrix RealInnerProductSpace
noncomputable section

variable {N L : Type} [Fintype N] [DecidableEq N] [Fintype L] [DecidableEq L]
  {p m n M : ℕ} [Fact p.Prime]

variable {F : Type} [Field F]

def core (e : N ≃ L) : CoreGroup N F ≃* CoreGroup L F where
  toFun g := ⟨Matrix.reindex e e g.val,(Matrix.det_reindex_self e _).trans g.property⟩
  invFun g := ⟨Matrix.reindex e.symm e.symm g.val,
    (Matrix.det_reindex_self e.symm _).trans g.property⟩
  left_inv _ := Subtype.ext ((Matrix.reindex e e).symm_apply_apply _)
  right_inv _ := Subtype.ext ((Matrix.reindex e e).apply_symm_apply _)
  map_mul' g h := Subtype.ext (map_mul (Matrix.reindexRingEquiv F e) g.val h.val)

theorem intertwine (e : N ≃ L) (g : CoreGroup N F) :
    inc F e * g.val = (core e g).val * inc F e := by
  have he : inc F e = (inc F e.symm)ᵀ := by
    ext i j
    simp only [Matrix.transpose_apply,Frames.inc_apply,Equiv.eq_symm_apply,eq_comm]
  rw [Frames.mul_inc,he,Frames.inc_mul]
  ext i j
  change g.val (e.symm i) j = g.val (e.symm i) (e.symm (e j))
  rw [e.symm_apply_apply]

theorem undo (e : N ≃ L) (v : Triple L F) :
    push (inc F e) (push (inc F e.symm) v) = v := by
  rw [Frames.push_mul,Frames.inc_comp,Equiv.self_comp_symm]
  exact Frames.push_one _

variable {T : Type}

def words (m : ℕ) (T : Type) (p : ℕ) [Fact p.Prime] (e : N ≃ L) :
    Space m T N p →* Space m T L p :=
  applyLinear (push (inc (ZMod p) e)) m T

theorem words_core (e : N ≃ L) (g : CoreGroup N (ZMod p)) (x : Space m T N p) :
    words m T p e (rotate m T N p g x) = rotate m T L p (core e g) (words m T p e x) := by
  change applyLinear (push (inc (ZMod p) e)) m T (applyLinear (push g.val) m T x) =
    applyLinear (push (core e g).val) m T (applyLinear (push (inc (ZMod p) e)) m T x)
  rw [apply_comp,apply_comp]
  have he : (push (inc (ZMod p) e)).comp (push g.val) =
      (push (core e g).val).comp (push (inc (ZMod p) e)) := by
    apply LinearMap.ext
    intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,Frames.push_mul,Frames.push_mul,intertwine]
  rw [he]

def full (m : ℕ) (T : Type) (p : ℕ) [Fact p.Prime] (e : N ≃ L) :
    Total m T N p →* Total m T L p :=
  SemidirectProduct.map (words m T p e) (core e).toMonoidHom (fun g =>
    MonoidHom.ext fun x => words_core e g x)

end
end Multiplicity.Transfer

