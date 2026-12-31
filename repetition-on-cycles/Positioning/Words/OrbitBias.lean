import Positioning.Elimination.Degree
import Positioning.Words.Extension

/-! No nonzero scalar character is constant on a generating core orbit.
The all-matrix identity test also reaches the zero substitution. -/
namespace Multiplicity.Words
open Differences
open scoped Classical BigOperators
noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] {m p L : ℕ} [Fact p.Prime]

variable [DecidableEq I] {s : Finset I} {x y : Space m I N p}

open Elimination ZMod

def orbitMap (x : Space m I N p) (g : CoreGroup N (ZMod p)) := rotate m I N p g x

def orbitSpan (x : Space m I N p) := span (orbitMap x)

theorem orbit_le (hx : x ∈ letters m s N p) : orbitSpan x ≤ letters m s N p :=
  span_le fun _ => rotate_mem _ hx

theorem orbit_length (hL : (m+1)^s.card ≤ L) (hx : x ∈ letters m s N p) :
    Length (orbitSpan x) L := fun g hg => length_le hL g (orbit_le hx hg)

variable [Finite I] (R : Room N p L) (hL : (m+1)^s.card ≤ L)
  (hx : x ∈ letters m s N p)
include R hL hx

theorem orbit_nonconstant {χ : orbitSpan x → ZMod p}
    (hχ : ∀ a b, χ (a*b) = χ a + χ b) (hne : ∃ a, χ a ≠ 0) :
    ¬Flat (fun g => χ (inside (orbitMap x) g)) := by
  intro hh
  let f : Mat N (ZMod p) → orbitSpan x := fun A =>
    ⟨_,all_matrices R hL hx (orbitSpan x) (fun g => (inside (orbitMap x) g).property) A⟩
  let u := χ (inside (orbitMap x) 1)
  have he := (scalar_degree (orbit_length hL hx) χ hχ f (matrix_curve hx)).sub
    (constant _ u)
  have hp := Differences.extend he R.width R.field (fun A hA =>
    sub_eq_zero.mpr (hh ⟨A,hA⟩ 1)) 0
  have hf : f 0 = 1 := Subtype.ext (substMat_zero hx)
  change χ (f 0) - u = 0 at hp
  rw [hf,show χ 1 = 0 by simpa using hχ 1 1,zero_sub,neg_eq_zero] at hp
  obtain ⟨a,ha⟩ := hne
  exact ha (span_zero χ hχ (fun g => (hh g 1).trans hp) _)

def orbitDegree (n L : ℕ) := (degree n + degree n)*L

theorem chart_bound {χ : orbitSpan x → ZMod p}
    (hχ : ∀ a b, χ (a*b) = χ a + χ b) (hne : ∃ a, χ a ≠ 0) (g : SL N (ZMod p)) :
    ‖𝔼 w, stdAddChar (χ (inside (orbitMap x) (chart w * g)))‖ ≤
      cost p (orbitDegree (Fintype.card N) L + 1) := by
  have hf := scalar_degree (orbit_length hL hx) χ hχ
    (fun w => inside (orbitMap x) (chart w * g)) (triple_curve hx (chart_right g))
  apply cancel _ hf
  intro hh
  apply orbit_nonconstant R hL hx hχ hne
  intro a b
  obtain ⟨t,ht⟩ := chart_surjective (a*g⁻¹)
  obtain ⟨u,hu⟩ := chart_surjective (b*g⁻¹)
  simpa only [ht,hu,inv_mul_cancel_right] using hh t u

end
end Multiplicity.Words
