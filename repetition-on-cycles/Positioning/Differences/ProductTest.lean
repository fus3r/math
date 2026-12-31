import Positioning.Differences.Torus

/-!
Product-one testing for interaction order d with at least 2d
independent coordinates. The units have cardinality prime to the
characteristic of the target field.
-/
namespace Multiplicity.Differences
open Finset
open scoped BigOperators Classical
noncomputable section

variable {N U W F : Type*} [DecidableEq N] [Field F] {s : Finset N} {d : ℕ}

variable [CommGroup U] {f : (N → U) → F} {i j : N}

theorem patch_prod {t : Finset N} (ht : t ⊆ s) (x y : N → U) :
    (∏ i ∈ s, patch t x y i) = (∏ i ∈ s \ t, y i) * ∏ i ∈ t, x i := by
  rw [← prod_sdiff (f := patch t x y) ht]
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2)
    (prod_congr rfl fun _ hi => ite_eq_left hi)

variable [Fintype U]

theorem Balanced.static (hc : (Fintype.card U : F) ≠ 0) (h : Interaction d s f)
    (hs : d < s.card) (hb : Balanced s f) (x : N → U) (hi : i ∈ s) (u : U) :
    f (turn i u x) = f x := by
  induction d generalizing i s f x u with
  | zero => exact (h _).trans (h _).symm
  | succ d ih =>
    obtain ⟨j,hj,hji⟩ := exists_mem_ne (by omega : 1 < s.card) i
    have hu := erase_subset i s
    have he := h (s.erase i) hu (turn i u x) x
    have hv := hb.patch hu (turn i u x) x
    have ht : d < (s.erase i).card := by rw [card_erase_of_mem hi]; omega
    have hy := mem_erase.mpr ⟨hji,hj⟩
    rw [hb x i hi j hj u]
    apply turn_const hc
    intro v
    have hh := ih he ht hv x hy v
    simp only [patch_turn hy,patch_out (notMem_erase i s),patch_same] at hh
    rw [turn_comm,hb _ i hi j hj,turn_mul,hb _ i hi j hj] at hh
    exact hh

theorem product_test (hc : (Fintype.card U : F) ≠ 0) (h : Interaction d s f)
    (hs : 2*d ≤ s.card) (c : U) (hz : ∀ x, (∏ i ∈ s, x i) = c → f x = 0) :
    ∀ x, f x = 0 := by
  induction d generalizing s f c with
  | zero => exact h
  | succ d ih =>
    have hb : Balanced s f := by
      intro x i hi j hj u
      by_cases he : j = i
      · rw [he]
      let t := (s.erase i).erase j
      have ht : t ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
      have hd : 2*d ≤ t.card := by
        unfold t
        rw [card_erase_of_mem (mem_erase.mpr ⟨he,hj⟩),card_erase_of_mem hi]
        omega
      have hi' : i ∉ t := fun h' => notMem_erase i s (mem_of_mem_erase h')
      have hj' : j ∉ t := notMem_erase _ _
      let z := u * ∏ k ∈ s \ t, x k
      have hh := ih (h t ht (turn i u x) (turn j u x)) hd (z⁻¹*c)
      have hu : ∀ y, (∏ k ∈ t, y k) = z⁻¹*c →
          f (patch t y (turn i u x)) - f (patch t y (turn j u x)) = 0 := by
        intro y hy
        have h₁ := turn_prod (mem_sdiff.mpr ⟨hi,hi'⟩) u x
        have h₂ := turn_prod (mem_sdiff.mpr ⟨hj,hj'⟩) u x
        rw [hz _ (by rw [patch_prod ht,h₁,hy]; exact mul_inv_cancel_left _ _),
          hz _ (by rw [patch_prod ht,h₂,hy]; exact mul_inv_cancel_left _ _),sub_zero]
      simpa only [patch_out hi',patch_out hj',sub_eq_zero] using hh hu x
    intro x
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
    rw [← hb.static hc h (by omega) x hi (c / ∏ k ∈ s, x k)]
    exact hz _ (by rw [turn_prod hi,div_mul_cancel])

end
end Multiplicity.Differences
