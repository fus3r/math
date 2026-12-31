import Positioning.Expansion.Parallel

/-! Displacements are group seminorms. A parallel shear costs at
most the sum of the costs of its individual updates. -/
namespace Multiplicity.Expansion
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section


variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def cost (π : Unitary G E) (x : E) : GroupSeminorm G where
  toFun g := ‖π g x - x‖
  map_one' := by rw [map_one]; change ‖x - x‖ = 0; simp
  mul_le' g h := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (π g x) _).trans ?_
    rw [action,← map_sub,LinearIsometryEquiv.norm_map,add_comm]
  inv' g := Abelian.inverse π g x

open Words Matrix
open Frames (col col_other col_self)
open scoped Matrix
variable {B N : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N]
    {p : ℕ} [Fact p.Prime] {c : B}

variable (f : GroupSeminorm (CoreGroup (B × N) (ZMod p))) {d : ℝ}

theorem four_cost {i j : B} (h : i ≠ j) (u : Mat N (ZMod p)) :
    f (Frames.shear h ((4:ℕ) • u)) ≤ 4 * f (Frames.shear h u) := by
  rw [show 4 = 2*2 by rfl,mul_smul,two_nsmul,two_nsmul,Frames.shear_sum,Frames.shear_sum]
  exact (map_mul_le_add f _ _).trans (by linarith [map_mul_le_add f (Frames.shear h u) (Frames.shear h u)])

theorem parallel_cost (j : Rows c) (u : Mat N (ZMod p)) (s : Rows c → Bool)
    (hu : ∀ i : Rows c, ∀ h : i.val ≠ j.val, f (Frames.shear h u) ≤ d) (hd : 0 ≤ d)
    (hc : Fintype.card (Rows c) = 47) :
    f (parallel j (mask j u s) (by simp [mask])) ≤ 188*d := by
  let a (i : Rows c) : Column (Rows c) N p := Pi.single i (mask j u s i)
  have hz (i) : a i j = 0 := by
    by_cases h : j = i
    · simp [a,← h,mask]
    simp [a,h]
  have hs (T : Finset (Rows c)) : (∑ i ∈ T, a i) j = 0 := by simp [Finset.sum_apply,hz]
  have he (i) : f (parallel j (a i) (hz i)) ≤ 4*d := by
    by_cases h : i ≠ j ∧ s i
    · have h' : i.val ≠ j.val := fun e => h.1 (Subtype.ext e)
      simp only [show a i = Pi.single i ((4:ℕ) • u) by simp [a,mask,h.1,h.2],
        parallel_single h.1]
      exact (four_cost f _ _).trans (mul_le_mul_of_nonneg_left (hu i h') (by norm_num))
    have ht : a i = 0 := by simp [a,mask,h]
    simp [ht,parallel_zero]
    positivity
  have hh (T : Finset (Rows c)) :
      f (parallel j (∑ i ∈ T, a i) (hs T)) ≤ T.card * (4*d) := by
    induction T using Finset.induction_on with
    | empty => simp [parallel_zero]
    | @insert i T hi ih =>
      simp only [sum_insert hi,parallel_add j _ _ (hz i) (hs T),card_insert_of_notMem hi,
        Nat.cast_add,Nat.cast_one]
      exact (map_mul_le_add _ _ _).trans (by linarith [he i])
  have ht := hh univ
  have hm : ∑ i, a i = mask j u s := by
    funext k
    rw [Finset.sum_apply]
    simp [a,sum_pi_single]
  simp only [hm,card_univ,hc] at ht
  push_cast at ht
  linarith

end
end Multiplicity.Expansion

