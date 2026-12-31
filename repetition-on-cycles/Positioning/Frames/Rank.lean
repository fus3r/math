import Positioning.Words.Extension

/-!
The compression step in §7. A degree-d test on a sum is determined
by its subsums of size at most d. Apply this to matrices, then use
separation by a character of the local word subgroup.
-/
namespace Multiplicity.Frames
open Differences Finset
open scoped BigOperators Classical
noncomputable section

variable {I W F : Type*} [AddCommMonoid W] [Field F] {d : ℕ}

theorem subsums {f : W → F} (hf : Degree d f) (s : Finset I) (a : I → W)
    (h : ∀ t ⊆ s, t.card ≤ d → f (∑ i ∈ t, a i) = 0) : f (∑ i ∈ s, a i) = 0 := by
  induction d generalizing f s with
  | zero =>
    have hh := h ∅ (empty_subset _) le_rfl
    rw [sum_empty] at hh
    have hu := (Vanish.step hf (∑ i ∈ s, a i)) 0
    simpa [delta,hh] using hu
  | succ d ih =>
    induction s using Finset.induction_on with
    | empty => exact h _ Subset.rfl (by simp)
    | @insert i s hi jh =>
      have hz := jh (fun t ht => h t (ht.trans (subset_insert _ _)))
      have hv : Degree d (delta (a i) f) := Vanish.step hf _
      have ht := ih hv s (by
        intro t ht hn
        have hi' : i ∉ t := fun e => hi (ht e)
        unfold delta
        rw [add_comm,← sum_insert hi',h _ (insert_subset_insert i ht) (by
          rw [card_insert_of_notMem hi']; omega),h t (ht.trans (subset_insert _ _)) (by omega),
          sub_zero])
      rw [sum_insert hi,add_comm]
      simpa only [delta,hz,sub_zero] using ht

open Matrix

variable {N C : Type*} [Fintype N] [DecidableEq N] [Fintype C]

omit [Fintype N] in
theorem factor (s : Finset N) (hs : s.card ≤ Fintype.card C) :
    ∃ (U : Matrix N C F) (V : Matrix C N F), U * V = ∑ i ∈ s, Matrix.single i i 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card s ≤ Fintype.card C by simpa using hs)
  refine ⟨∑ i : s, Matrix.single i.val (e i) 1,∑ i : s, Matrix.single (e i) i.val 1,?_⟩
  rw [Matrix.sum_mul,Finset.sum_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl)]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single i,Matrix.single_mul_single_same,one_mul]
  · intro j _ hj
    exact Matrix.single_mul_single_of_ne _ _ _ _ (e.injective.ne hj.symm) _
  · simp

theorem low_rank {g : Matrix N N F → F} (hg : Degree d g) (hc : d ≤ Fintype.card C)
    (h : ∀ (U : Matrix N C F) (V : Matrix C N F), g (U*V) = 0) (A : Matrix N N F) :
    g A = 0 := by
  have he := subsums hg univ (fun i => A * Matrix.single i i 1) (by
    intro t _ ht
    obtain ⟨U,V,hUV⟩ := factor (F := F) t (ht.trans hc)
    rw [← Matrix.mul_sum,← hUV,← Matrix.mul_assoc,h])
  simpa only [← Matrix.mul_sum,Matrix.sum_single_one,mul_one] using he

open Words

theorem compressed [DecidableEq I] [Finite I] {m p L : ℕ} [Fact p.Prime] {s : Finset I}
    {x : Space m I N p} (hp : L < p) (hL : (m+1)^s.card ≤ L) (hc : 2*L ≤ Fintype.card C)
    (hx : x ∈ letters m s N p) (B : Subgroup (Space m I N p))
    (h : ∀ (U : Matrix N C (ZMod p)) (V : Matrix C N (ZMod p)), substMat (U*V) m I x ∈ B) :
    x ∈ B := by
  let _ : Finite (Module.Dual (ZMod p) (Triple N (ZMod p))) := dual_finite
  have ht := detect hp (length_le hL) (fun A => substMat_mem A hx) (matrix_curve hx) B
    (fun _ hg hb => low_rank hg hc fun U V => hb _ (h U V)) 1
  rwa [substMat_one] at ht

end
end Multiplicity.Frames

