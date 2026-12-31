import Positioning.Blocks.Entries

/-! A rank-one perturbation gives the simultaneous kernel of two blocks.
This allows elimination without losing a dimension-dependent factor. -/
namespace Multiplicity.Blocks
open Finset Words Matrix
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

def column (y : N → F) (k : N) : Mat N F := Matrix.of fun i j => if k = j then y i else 0

theorem column_apply (y z : N → F) (k : N) : column y k *ᵥ z = z k • y := by
  ext i
  simp [mulVec, dotProduct, column, mul_comm]

def ker (A : Mat N F) := {v | A *ᵥ v = 0}

theorem smaller {P D : Mat N F} {v : N → F}
    (hv : P *ᵥ v = 0) (hd : D *ᵥ v ≠ 0) : ∃ U, ker (P + U * D) ⊂ ker P := by
  have hn : ¬ Function.Surjective P.mulVec := by
    intro h
    have e := mulVec_injective_iff_isUnit.mpr (mulVec_surjective_iff_isUnit.mp h)
    exact hd (by rw [e (hv.trans (P.mulVec_zero).symm),mulVec_zero])
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨y,hy⟩ := hn
  have hy0 : y ≠ 0 := fun h => hy 0 (by rw [h,mulVec_zero])
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hd
  refine ⟨column y k,?_,?_⟩
  · intro w hw
    change (P + column y k * D) *ᵥ w = 0 at hw
    rw [add_mulVec,← mulVec_mulVec,column_apply] at hw
    change P *ᵥ w = 0
    by_cases h : (D *ᵥ w) k = 0
    · simpa [h] using hw
    apply False.elim
    apply hy ((-(D *ᵥ w) k)⁻¹ • w)
    rw [mulVec_smul,eq_neg_of_add_eq_zero_left hw,← neg_smul,inv_smul_smul₀ (neg_ne_zero.mpr h)]
  · intro h
    have he : (P + column y k * D) *ᵥ v = 0 := h hv
    rw [add_mulVec,← mulVec_mulVec,column_apply,hv,zero_add] at he
    exact hy0 ((smul_eq_zero.mp he).resolve_left hk)

theorem pivot [Fintype F] (A D : Mat N F) :
    ∃ U, ∀ v, (A + U * D) *ᵥ v = 0 → A *ᵥ v = 0 ∧ D *ᵥ v = 0 := by
  obtain ⟨U,_,hm⟩ := univ.exists_min_image (fun U : Mat N F => (ker (A + U * D)).ncard)
    univ_nonempty
  refine ⟨U, fun v hv => ?_⟩
  by_cases h : D *ᵥ v = 0
  · rw [add_mulVec,← mulVec_mulVec,h,mulVec_zero,add_zero] at hv
    exact ⟨hv,h⟩
  obtain ⟨V,hV⟩ := smaller hv h
  have he := hm (U + V) (mem_univ _)
  rw [Matrix.add_mul,← add_assoc] at he
  exact False.elim ((Set.ncard_lt_ncard hV).not_ge he)

end
end Multiplicity.Blocks

