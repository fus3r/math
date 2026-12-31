import Positioning.Blocks.Pivot

/-! Block columns away from the indices being processed remain fixed.
We sweep through the active rows to produce an invertible pivot. -/
namespace Multiplicity.Blocks
open Finset Words Matrix
open Frames (col col_other col_self shear)
open scoped Matrix Classical
noncomputable section

variable {B N F : Type} [Fintype B] [DecidableEq B] [Fintype N] [DecidableEq N] [Field F]

def Done (s : Finset B) (g : Big B N F) :=
  ∀ j ∉ s, ∀ i, block g i j = if i = j then 1 else 0

def Cheap (f : GroupSeminorm (Big B N F)) (d : ℝ) :=
  ∀ {i j : B} (h : i ≠ j) (u : Mat N F), f (shear h u) ≤ d

variable {f : GroupSeminorm (Big B N F)} {d : ℝ} {g : Big B N F} {s : Finset B} {i j : B}

theorem Cheap.row (hc : Cheap f d) (g : Big B N F) (h : i ≠ j) (u : Mat N F) :
    f g ≤ f (shear h u * g) + d := by
  have he := map_mul_le_add f (shear h u)⁻¹ (shear h u * g)
  rw [inv_mul_cancel_left,map_inv_eq_map,add_comm] at he
  exact he.trans (add_le_add le_rfl (hc h u))

theorem Done.row (h : Done s g) (hj : j ∈ s) (hij : i ≠ j) (u : Mat N F) :
    Done s (shear hij u * g) := by
  intro k hk l
  by_cases hl : l = i
  · have hn : j ≠ k := fun e => hk (e ▸ hj)
    rw [hl,same,h k hk,h k hk,ite_eq_right hn,Matrix.mul_zero,add_zero]
  · rw [other _ _ _ _ _ hl,h k hk]

theorem Done.inv (h : Done s g) : Done s g⁻¹ := by
  intro k hk l
  have he := mul g⁻¹ g l k
  rw [inv_mul_cancel,one] at he
  simpa [h k hk] using he.symm

theorem Done.inject (h : Done s g) (hj : j ∈ s) (v : N → F)
    (hv : ∀ i ∈ s, block g i j *ᵥ v = 0) : v = 0 := by
  have he := mul g⁻¹ g j j
  rw [inv_mul_cancel,one,ite_eq_left rfl] at he
  rw [← one_mulVec v,he,sum_mulVec]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ s
  · rw [← mulVec_mulVec,hv i hi,mulVec_zero]
  · have hji : j ≠ i := fun e => hi (e ▸ hj)
    rw [h.inv i hi,ite_eq_right hji,Matrix.zero_mul,zero_mulVec]

theorem Done.sweep [Fintype F] (h : Done s g) (hc : Cheap f d) (j : B) (t : Finset B)
    (ht : t ⊆ s.erase j) : ∃ a : Big B N F, f g ≤ f a + t.card * d ∧ Done s a ∧
      ∀ v, block a j j *ᵥ v = 0 → ∀ i ∈ t, block a i j *ᵥ v = 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨g,by simp,h,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨hne,his⟩ := mem_erase.mp (ht (mem_insert_self _ _))
    obtain ⟨a,ha,ha',ha''⟩ := ih ((subset_insert _ _).trans ht)
    obtain ⟨u,hu⟩ := pivot (block a j j) (block a i j)
    refine ⟨_,?_,ha'.row his hne.symm u,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul]
      linarith [hc.row a hne.symm u]
    intro v hv k hk
    rw [same] at hv
    have hk' : k ≠ j := (mem_erase.mp (ht hk)).1
    rw [other _ _ _ _ _ hk']
    obtain ⟨hj,hi'⟩ := hu v hv
    rcases mem_insert.mp hk with rfl | hk
    · exact hi'
    exact ha'' _ hj _ hk

theorem Done.unit [Fintype F] (h : Done s g) (hc : Cheap f d) (hj : j ∈ s) :
    ∃ a : Big B N F, f g ≤ f a + (s.erase j).card * d ∧ Done s a ∧ IsUnit (block a j j) := by
  obtain ⟨a,ha,ha',h0⟩ := h.sweep hc j (s.erase j) Subset.rfl
  refine ⟨a,ha,ha',mulVec_injective_iff_isUnit.mp ?_⟩
  intro v w he
  have hz : block a j j *ᵥ (v-w) = 0 := by rw [mulVec_sub,he,sub_self]
  apply sub_eq_zero.mp
  apply ha'.inject hj
  intro i hi
  by_cases hi' : i = j
  · exact hi'.symm ▸ hz
  exact h0 _ hz _ (mem_erase.mpr ⟨hi',hi⟩)

end
end Multiplicity.Blocks

