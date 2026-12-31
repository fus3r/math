import Positioning.Expansion.MergedCost
import Positioning.Expansion.Expands

/-! Six equal blocks suffice. This matches the rank quantifier
in the comparison theorem. -/
namespace Multiplicity.Expansion.Six
open Module Finset ZMod AddChar
open scoped BigOperators Classical InnerProductSpace ComplexConjugate
noncomputable section

open Layers (flag flag_true flag_false)
open Words
variable {p : ℕ} [Fact p.Prime] {I N : Type} [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N]

variable {B : Type} [Fintype B] [DecidableEq B] {c : B}
  (f : GroupSeminorm (CoreGroup (B × N) (ZMod p))) {d : ℝ} {X : Bool → Mat N (ZMod p)}
variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem elementary (π : Unitary (CoreGroup (B × N) (ZMod p)) E) (x : E)
    (hb : Fintype.card B = 6) (hp : 4 < p) (hg : Generates X)
    (hd : 0 ≤ d) (he : ∀ s, cost π x (Frames.block X s) ≤ d) :
    Blocks.Cheap (cost π x) (660*d) := by
  intro i j hij u
  have hc : Fintype.card (Rows j) = 5 := by
    have hh := Fintype.card_subtype_compl (fun i : B => i = j)
    rw [Fintype.card_subtype_eq,hb] at hh
    exact hh
  have hs {i j : B} (h : i ≠ j) (a : Option Bool) :
      cost π x (Frames.shear h (Frames.coeff X a)) ≤ d := by
    simpa only [Frames.block,dite_eq_left h] using he (i,j,a)
  rw [← single (⟨i,hij⟩ : Rows j)]
  apply relative (group j N p) π x hc hp hg hd
  · intro a
    rw [single]
    exact hs a.property none
  intro b s
  exact ⟨parallel b (merged X b s) (merged_zero _ _ _),fun v =>
    parallel_moves b _ v _,merged_cost _ b s hd hc hs⟩

theorem whole [Nonempty N] (π : Unitary (CoreGroup (B × N) (ZMod p)) E) (x : E)
    (hb : Fintype.card B = 6) (hp : 4 < p) (hn : Fintype.card N < p) (hg : Generates X)
    (hd : 0 ≤ d) (he : ∀ s, cost π x (Frames.block X s) ≤ d)
    (g : CoreGroup (B × N) (ZMod p)) : cost π x g ≤ 9552000*d := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc : Blocks.Cheap (cost π x) (660*d) := elementary π x hb hp hg hd he
  have hd' : 0 ≤ 660*d := by positivity
  have he : Blocks.Done univ g := fun k hk => (hk (mem_univ k)).elim
  have ht := he.eliminate hc hd' (fun i => by
    obtain ⟨j,hj⟩ := exists_ne i
    exact hc.corner hj.symm (by rw [ZMod.card]; exact hn))
  norm_num [hb] at ht
  linarith

open Selection Filter

theorem expands (hb : Fintype.card B = 6) : Selection.Expands B := by
  have : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  intro ε hε
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (ratio_lt (scale_one (B := B)))
  refine ⟨_,inferInstance,inferInstance,repeated B k,?_⟩
  intro N _ _ _ η hη
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := N)).ne'
  let e := Fintype.equivFinOfCardEq hn
  have hl := Differences.failure_limit (show Tendsto (id : ℕ → ℕ) atTop atTop from tendsto_id)
    ((2*n+1)*Fintype.card (N × N))
  filter_upwards [eventually_gt_atTop 4,eventually_gt_atTop (Fintype.card N),
    hl.eventually_lt_const hη] with p hp hN ht
  intro _
  refine lt_of_le_of_lt ?_ ((generic (p := p) e).trans_lt ht)
  apply expect_le_expect
  intro X _
  by_cases hx : Generates X
  · have hu : Uniform (Frames.block (B := B) X) 9552000 :=
      fun f _ hd he => whole _ _ hb hp hN hx hd he
    have hg : Good (repeated B k) ε X := by
      rw [Good,repeated_eval]
      exact power (hu.slow scale_one) (Real.sqrt_nonneg _) k hk.le
    rw [flag_false (not_not.mpr hx),flag_false (not_not.mpr hg)]
  rw [flag_true hx]
  unfold flag; split <;> norm_num

end
end Multiplicity.Expansion.Six

