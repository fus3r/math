import Positioning.Words.Parameters
import Positioning.Words.Separation
import Positioning.Words.Construction
import Positioning.Differences.Dense

/-! The full endomorphism monoid on the local word subgroup. -/
namespace Multiplicity.Words
open Differences
open scoped Classical
noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] {m p L : ℕ} [Fact p.Prime]

abbrev Space (m : ℕ) (I N : Type*) (p : ℕ) [Fact p.Prime] :=
  ArrayGroup m I (Triple N (ZMod p)) (ZMod p)

abbrev substMat (A : Mat N (ZMod p)) (m : ℕ) (I : Type*) :=
  applyLinear (tripleMap A) m I

abbrev corePerm (N : Type*) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] :=
  dualPerm (K := CoreGroup N (ZMod p)) (F := ZMod p) (V := Triple N (ZMod p))
    (tripleAction N (ZMod p))

abbrev rotate (m : ℕ) (I N : Type*) (p : ℕ) [Fact p.Prime] [Fintype N] [DecidableEq N] :=
  action (corePerm N p) m I (ZMod p)

theorem rotate_eq (g : CoreGroup N (ZMod p)) (x : Space m I N p) :
    rotate m I N p g x = substMat g.val m I x := rfl

theorem substMat_mul (A B : Mat N (ZMod p)) (x : Space m I N p) :
    substMat (A*B) m I x = substMat A m I (substMat B m I x) := by
  have he : tripleMap (A*B) = (tripleMap A).comp (tripleMap B) := by
    apply LinearMap.ext
    intro v
    change tripleMap (A*B) v = tripleMap A (tripleMap B v)
    simp [tripleMap,Matrix.mulVec_mulVec,Matrix.transpose_mul,mul_assoc]
  unfold substMat
  rw [apply_comp,he]

theorem substMat_one (x : Space m I N p) : substMat 1 m I x = x := by
  change rotate m I N p 1 x = x
  rw [map_one]; rfl

variable [DecidableEq I] {s : Finset I} {x y : Space m I N p}

abbrev letters (m : ℕ) (s : Finset I) (N : Type*) (p : ℕ) [Fact p.Prime] :=
  generated m s (Triple N (ZMod p)) (ZMod p)

theorem substMat_zero (hx : x ∈ letters m s N p) : substMat 0 m I x = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,hi,v,rfl⟩ := hx
    unfold substMat
    rw [apply_atom]
    have h₀ : tripleMap (0 : Mat N (ZMod p)) v = 0 := by
      change _ = (0,0,0)
      simp [tripleMap]
    rw [h₀,atom,coord_zero,letter_zero]
  | one => rw [map_one]
  | mul _ _ _ _ h₁ h₂ => rw [map_mul,h₁,h₂,one_mul]
  | inv _ _ h => rw [map_inv,h,inv_one]

theorem substMat_mem (A : Mat N (ZMod p)) (hx : x ∈ letters m s N p) :
    substMat A m I x ∈ letters m s N p := apply_mem _ hx

theorem rotate_mem (g : CoreGroup N (ZMod p)) (hx : x ∈ letters m s N p) :
    rotate m I N p g x ∈ letters m s N p := apply_mem _ hx

theorem matrix_curve (hx : x ∈ letters m s N p) :
    Curve 2 0 (fun A => substMat A m I x) :=
  triple_curve (d := 1) hx (fun _ _ => linear _ (fun _ _ => rfl))

end
end Multiplicity.Words
