import Positioning.Models.Live

/-! Block diagonal compression of the good part of the walk and test,
without changing either denominator. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)
variable {D : T.Place} {b c : T.Tag} {x y : T.Point}

def trim (D : T.Place) (j : Idx A F J) (x : T.Point) :=
  if W.Live D (.inl (pos j)) then T.act (W.letter j) x else 0

def surviving (D : T.Place) (l : L) (x : T.Point) :=
  if W.Survives D l then T.act (W.pair l) x else 0

def block (D : T.Place) (x : T.Point) := avg fun j => W.trim D j x

def check [Fintype L] (D : T.Place) (x : T.Point) := avg fun l => W.surviving D l x

theorem block_exact (hd : T.Stable D) (hx : x ∈ T.exactAt D) :
    W.block D x ∈ T.exactAt D := by
  apply Submodule.smul_mem
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [trim]; split
  · exact exact_stays hx (W.step_norm hd (show W.Live D (.inl (pos j)) from by assumption).1) (W.preserves j)
  · apply Submodule.zero_mem

theorem centered_inner (hb : T.Stable (data b)) (hc : T.Stable (data c))
    (hx : x ∈ piece b) (hy : y ∈ piece c) (j : Idx A F J) :
    ⟪W.centered j x,y⟫ = if b = c then ⟪W.trim (data b) j x,y⟫ else 0 := by
  rw [centered,W.mask_exact _ hx,trim]
  by_cases hn : ⟪T.act (W.letter j) x,y⟫ = 0
  · split_ifs <;> simp [hn]
  obtain ⟨rfl,he⟩ := W.step_support hb hc hx hy hn
  by_cases hu : T.Below (W.H (.inl (pos j))) (data b)
  · simp [Live,hu]
  · simp [Live,hu,he]

theorem test_inner (hb : T.Stable (data b)) (hc : T.Stable (data c))
    (hx : x ∈ piece b) (hy : y ∈ piece c) (l : L) :
    ⟪W.test l x,y⟫ = if b = c then ⟪W.surviving (data b) l x,y⟫ else 0 := by
  rw [test,mask_symm,W.mask_exact _ hx,W.mask_exact _ hy,surviving]
  by_cases hn : ⟪T.act (W.pair l) x,y⟫ = 0
  · split_ifs <;> simp [hn]
  obtain ⟨rfl,he,hu⟩ := W.pair_support hb hc hx hy hn
  by_cases h₁ : T.Below (W.H (.inr (l,false))) (data b) <;>
    by_cases h₂ : T.Below (W.H (.inr (l,true))) (data b) <;>
    simp [Survives,Live,h₁,h₂,he,hu]

variable {s : Finset T.Tag} {v w : T.Tag → T.Point}
    (hs : ∀ b ∈ s, T.Stable (data b)) (hv : Typed v) (hw : Typed w)
include hs hv hw

theorem walk_inner :
    ⟪W.walk (∑ b ∈ s, v b),∑ c ∈ s, w c⟫ =
      ∑ b ∈ s, ⟪W.block (data b) (v b),w b⟫ := by
  simp only [walk,block,avg_inner,W.centered_sum,sum_inner]
  rw [expect_sum_comm]
  refine sum_congr rfl fun b hb => ?_
  refine expect_congr rfl fun j _ => ?_
  rw [inner_sum,sum_eq_single_of_mem b hb]
  · rw [W.centered_inner (hs b hb) (hs b hb) (hv b) (hw b),ite_eq_left rfl]
  · intro c hc hn
    rw [W.centered_inner (hs b hb) (hs c hc) (hv b) (hw c),ite_eq_right hn.symm]

theorem slots_inner [Fintype L] :
    ⟪W.slots (∑ b ∈ s, v b),∑ c ∈ s, w c⟫ =
      ∑ b ∈ s, ⟪W.check (data b) (v b),w b⟫ := by
  simp only [slots,check,avg_inner,W.test_sum,sum_inner]
  rw [expect_sum_comm]
  refine sum_congr rfl fun b hb => ?_
  refine expect_congr rfl fun l _ => ?_
  rw [inner_sum,sum_eq_single_of_mem b hb]
  · rw [W.test_inner (hs b hb) (hs b hb) (hv b) (hw b),ite_eq_left rfl]
  · intro c hc hn
    rw [W.test_inner (hs b hb) (hs c hc) (hv b) (hw c),ite_eq_right hn.symm]

end Sample

end
end Multiplicity.Models

