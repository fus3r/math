import Positioning.Frames.Grid

/-! Integral coordinates for testing polynomial identities. We leave
the denominators out of the Lagrange basis, so that each evaluation
commutes with reduction modulo every prime. -/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {Z W F : Type*} [Fintype Z] {d p : ℕ} [Fact p.Prime]

variable {R : Type*} [CommRing R]

def weight (i : Fin (d+1)) (t : R) : R :=
  ∏ j ∈ univ.erase i, (t - (j.val : R))

def feature (d : ℕ) (x : Z → R) : Grid Z d → R :=
  fun i => ∏ z, weight (i z) (x z)

theorem weight_degree [Field F] [AddCommMonoid W] {n : ℕ} (i : Fin (d+1))
    {f : W → F} (h : Degree n f) : Degree (n*d) (fun x => weight i (f x)) := by
  have ht := Degree.finprod (univ.erase i) (fun j x => f x - (j.val : F))
    (fun j _ => h.sub (constant _ _))
  simpa only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    Nat.add_sub_cancel,weight] using ht

theorem feature_degree [Field F] [AddCommMonoid W] {n : ℕ} (i : Grid Z d)
    {f : W → Z → F} (h : ∀ z, Degree n (fun x => f x z)) :
    Degree (n*d*Fintype.card Z) (fun x => feature d (f x) i) := by
  have ht := Degree.finprod univ (fun z x => weight (i z) (f x z))
    (fun z _ => weight_degree _ (h z))
  rw [card_univ] at ht
  exact ht

theorem feature_separate (i : Grid Z d) :
    Separate d (fun x : Z → ZMod p => feature d x i) := by
  intro x z
  have he (t : ZMod p) : feature d (Function.update x z t) i =
      weight (i z) t * ∏ y ∈ univ.erase z, weight (i y) (x y) := by
    unfold feature
    rw [← mul_prod_erase _ _ (mem_univ z),Function.update_self]
    congr 1
    exact prod_congr rfl fun y hy => by rw [Function.update_of_ne (mem_erase.mp hy).1]
  simp only [he]
  have h := weight_degree (i z) (linear (fun t : ZMod p => t) (fun _ _ => rfl))
  rw [one_mul] at h
  exact h.scale_right _

theorem feature_off {i j : Grid Z d} (h : j ≠ i) : feature d (node R i) j = 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp h
  apply prod_eq_zero (mem_univ z)
  exact prod_eq_zero (mem_erase.mpr ⟨hz.symm,mem_univ _⟩) (sub_self _)

theorem feature_diag (hp : d < p) (i : Grid Z d) : feature d (node (ZMod p) i) i ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro z _
  apply prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  apply (mem_erase.mp hj).1
  apply Fin.ext
  have he' := congrArg ZMod.val he.symm
  simp only [node,ZMod.val_natCast,Nat.mod_eq_of_lt (show j.val < p by omega),
    Nat.mod_eq_of_lt (show (i z).val < p by omega)] at he'
  exact he'

theorem interpolate (hp : d < p) {f : (Z → ZMod p) → ZMod p} (h : Degree d f) :
    ∃ c : Grid Z d → ZMod p, ∀ x, f x = ∑ i, c i * feature d x i := by
  let c := fun i : Grid Z d => f (node (ZMod p) i) / feature d (node (ZMod p) i) i
  refine ⟨c,fun x => sub_eq_zero.mp ?_⟩
  apply grid (d := d) (f := fun x => f x - ∑ i, c i * feature d x i) _ _ x
  · intro y z
    exact (separate h y z).sub (Degree.sum univ
      (fun i t => c i * feature d (Function.update y z t) i)
      (fun i _ => (feature_separate i y z).scale _))
  · intro i
    rw [sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by rw [feature_off hj,mul_zero])]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (feature_diag hp i)).symm

theorem feature_cast (d : ℕ) (x : Z → ℤ) :
    feature d (fun z => (x z : R)) = fun i => Int.cast (R := R) (feature d x i) := by
  ext i
  simp [feature,weight,Int.cast_prod]

end
end Multiplicity.Frames

