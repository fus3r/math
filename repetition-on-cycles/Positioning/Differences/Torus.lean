import Positioning.Differences.Interaction
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Test low-degree functions on a torus by a fibre of the product map.
The argument uses only finite differences and averaging over the units.
-/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {N U W F : Type*} [DecidableEq N] [Field F] {s : Finset N} {d : ℕ}

variable [CommGroup U] {f : (N → U) → F} {i j : N}

def turn (i : N) (u : U) (x : N → U) : N → U := fun k =>
  if k = i then u * x i else x k

theorem turn_mul (i : N) (u v : U) (x : N → U) :
    turn i u (turn i v x) = turn i (u*v) x := by
  ext k
  by_cases h : k = i <;> simp [turn,h,mul_assoc]

theorem turn_comm (i j : N) (u v : U) (x : N → U) :
    turn i u (turn j v x) = turn j v (turn i u x) := by
  by_cases hij : i = j
  · rw [hij,turn_mul,turn_mul,mul_comm]
  ext k
  by_cases hi : k = i
  · simp [turn,hi,hij]
  by_cases hj : k = j
  · simp [turn,hj,Ne.symm hij]
  · simp [turn,hi,hj]

theorem turn_prod (hi : i ∈ s) (u : U) (x : N → U) :
    ∏ k ∈ s, turn i u x k = u * ∏ k ∈ s, x k := by
  rw [← mul_prod_erase s _ hi,← mul_prod_erase s x hi]
  rw [show turn i u x i = u*x i by simp [turn],mul_assoc]
  have he : ∏ k ∈ s.erase i, turn i u x k = ∏ k ∈ s.erase i, x k :=
    prod_congr rfl fun _ hk => ite_eq_right (mem_erase.mp hk).1
  rw [he]

theorem patch_turn (hi : i ∈ s) (u : U) (x y : N → U) :
    patch s (turn i u x) y = turn i u (patch s x y) := by
  funext k
  by_cases hk : k = i <;> simp [patch,turn,hk,hi]

theorem patch_out (hi : i ∉ s) (u : U) (x : N → U) :
    patch s x (turn i u x) = turn i u x := by
  funext k
  by_cases hk : k = i <;> simp [patch,turn,hk,hi]

omit [CommGroup U] in
@[simp] theorem patch_same (s : Finset N) (x : N → U) : patch s x x = x := by
  ext; simp [patch]

def Balanced (s : Finset N) (f : (N → U) → F) : Prop :=
  ∀ x, ∀ i ∈ s, ∀ j ∈ s, ∀ u, f (turn i u x) = f (turn j u x)

theorem Balanced.patch (h : Balanced s f) {t : Finset N} (ht : t ⊆ s) (y z : N → U) :
    Balanced t (fun x => f (patch t x y) - f (patch t x z)) := by
  intro x i hi j hj u
  simp only [patch_turn hi,patch_turn hj,h _ _ (ht hi) _ (ht hj)]

variable [Fintype U]

theorem turn_const {i : N} {x : N → U} {u : U} (hc : (Fintype.card U : F) ≠ 0)
    (h : ∀ v, f (turn i (u*v) x) - f (turn i v x) = f (turn i u x) - f x) :
    f (turn i u x) = f x := by
  have he := sum_congr (s₁ := univ) rfl (fun v _ => h v)
  have ht := Equiv.sum_comp (Equiv.mulLeft u) (fun v => f (turn i v x))
  rw [sum_sub_distrib,show ∑ v, f (turn i (u*v) x) = ∑ v, f (turn i v x) from ht,
    sub_self,sum_const,card_univ,nsmul_eq_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hc)

end
end Multiplicity.Differences
