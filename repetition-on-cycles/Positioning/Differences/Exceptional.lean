import Positioning.Differences.Calculus
import Positioning.Layers.Prime
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-!
The directions with constant increment form an additive subgroup.
If proper, these directions contribute at most one part in p.
-/
namespace Multiplicity.Differences
open Finset ZMod
open scoped BigOperators Classical
noncomputable section

variable {W : Type*} [AddCommGroup W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]

def Flat (f : W → ZMod p) := ∀ x y, f x = f y

variable (f : W → ZMod p)

def exceptional : AddSubgroup W where
  carrier := {a | Flat (delta a f)}
  zero_mem' := by intro x y; simp [delta]
  add_mem' {a b} ha hb := by
    change Flat (delta a f) at ha
    change Flat (delta b f) at hb
    intro x y
    have hu := ha x y
    have hv := hb (x+a) (y+a)
    unfold delta at *
    rw [← add_assoc,← add_assoc]
    linear_combination hu + hv
  neg_mem' {a} ha := by
    change Flat (delta a f) at ha
    intro x y
    have hh := ha (x + -a) (y + -a)
    unfold delta at *
    simp only [neg_add_cancel_right] at hh
    linear_combination -hh

open Layers

theorem single_exception {H : AddSubgroup W} {a : W} (ha : a ∉ H) (x : W)
    (u v : ZMod p) (hu : x + u • a ∈ H) (hv : x + v • a ∈ H) : u = v := by
  by_contra hn
  apply ha
  have he : (u-v) • a ∈ H := by
    simpa only [sub_smul,add_sub_add_left_eq_sub] using H.sub_mem hu hv
  have ht := H.nsmul_mem he ((u-v)⁻¹).val
  rwa [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,inv_smul_smul₀ (sub_ne_zero.mpr hn)] at ht

variable [Fintype W]

theorem exceptional_bound {a : W} (ha : ¬ Flat (delta a f)) :
    (𝔼 b, flag (Flat (delta b f))) ≤ 1/(p:ℝ) := by
  have he (t : ZMod p) :
      (𝔼 b, flag (Flat (delta (b + t • a) f))) = 𝔼 b, flag (Flat (delta b f)) :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ (fun _ => rfl)
  calc
    _ = 𝔼 t : ZMod p, 𝔼 b, flag (Flat (delta (b + t • a) f)) := by
      simp only [he,Fintype.expect_const]
    _ ≤ _ := by
      rw [expect_comm]
      refine expect_le univ_nonempty fun b _ => ?_
      simpa only [ZMod.card] using unique_flag (fun t : ZMod p => Flat (delta (b + t • a) f))
        (single_exception (H := exceptional f) (p := p) ha b)

end
end Multiplicity.Differences
