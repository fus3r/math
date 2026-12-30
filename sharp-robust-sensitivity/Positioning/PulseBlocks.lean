import Positioning.PulseMoment
import Mathlib.Logic.Equiv.Fin.Basic

namespace Pulse
open Strip Finset
noncomputable section

variable {n L : ℕ}

def pBlock (L : ℕ) (i : Fin n) : Finset (Fin (n*L)) :=
  Finset.univ.image fun j : Fin L => finProdFinEquiv (i,j)

def pBlocks (L : ℕ) (S : Finset (Fin n)) : Finset (Fin (n*L)) :=
  S.biUnion (pBlock L)

theorem mem_pBlock (x : Fin (n*L)) (i : Fin n) :
    x ∈ pBlock L i ↔ (finProdFinEquiv.symm x).1 = i := by
  obtain ⟨⟨a,b⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp [pBlock, eq_comm]

theorem mem_pBlocks (x : Fin (n*L)) (S : Finset (Fin n)) :
    x ∈ pBlocks L S ↔ (finProdFinEquiv.symm x).1 ∈ S := by
  simp [pBlocks, mem_pBlock]

theorem pBlocks_injective (hL : 0 < L) :
    Function.Injective (pBlocks (n:=n) L) := by
  intro S T h
  ext i
  let j : Fin L := ⟨0,hL⟩
  have he : finProdFinEquiv (i,j) ∈ pBlocks L S ↔ finProdFinEquiv (i,j) ∈ pBlocks L T := by rw [h]
  simpa only [mem_pBlocks, Equiv.symm_apply_apply] using he

theorem pBlock_disjoint (S : Finset (Fin n)) (L : ℕ) :
    (↑S : Set (Fin n)).PairwiseDisjoint (pBlock L) := by
  intro i _ j _ h
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact h (((mem_pBlock x i).mp hi).symm.trans ((mem_pBlock x j).mp hj))

theorem pBlock_card (L : ℕ) (i : Fin n) : (pBlock L i).card = L := by
  unfold pBlock
  have hi : Function.Injective (fun j : Fin L => finProdFinEquiv (i,j)) := by
    intro x y he
    exact (Prod.mk.inj (finProdFinEquiv.injective he)).2
  rw [card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

theorem pBlocks_card (L : ℕ) (S : Finset (Fin n)) : (pBlocks L S).card = S.card * L := by
  unfold pBlocks
  rw [Finset.card_biUnion (pBlock_disjoint S L)]
  simp [pBlock_card]

def packParity (n L : ℕ) (x : Word (n*L)) : Word n :=
  fun i => decide (wal (pBlock L i) x = -1)

theorem packParity_val (x : Word (n*L)) (i : Fin n) :
    val (packParity n L x i) = wal (pBlock L i) x := by
  have he := wal_sq (pBlock L i) x
  by_cases hn : wal (pBlock L i) x = -1
  · simp [packParity, hn, val]
  · have hh : wal (pBlock L i) x = 1 := by
      have hh : (wal (pBlock L i) x + 1) * (wal (pBlock L i) x - 1) = 0 := by
        linarith
      rcases mul_eq_zero.mp hh with h|h
      · exact False.elim (hn (by linarith))
      · linarith
    norm_num [packParity, hh, val]

theorem packParity_wal (x : Word (n*L)) (S : Finset (Fin n)) :
    wal S (packParity n L x) = wal (pBlocks L S) x := by
  unfold wal pBlocks
  rw [Finset.prod_biUnion (pBlock_disjoint S L)]
  apply Finset.prod_congr rfl
  intro i _
  exact packParity_val x i

theorem val_inj {b c : Bool} (h : val b = val c) : b = c := by
  cases b <;> cases c <;> simp [val] at h ⊢ <;> linarith

theorem packParity_flip (x : Word (n*L)) (j : Fin (n*L)) :
    packParity n L (Strip.flip j x) =
      Strip.flip (finProdFinEquiv.symm j).1 (packParity n L x) := by
  funext i
  apply val_inj
  rw [packParity_val]
  by_cases h : i = (finProdFinEquiv.symm j).1
  · subst i
    rw [wal_flip ((mem_pBlock _ _).mpr rfl), flip_same, val_not, packParity_val]
  · rw [wal_flip_out (show j ∉ pBlock L i from fun h' => h ((mem_pBlock _ _).mp h').symm),
        flip_other h, packParity_val]

theorem packParity_sens (f : Word n → Bool) (x : Word (n*L)) :
    sens (f ∘ packParity n L) x = sens f (packParity n L x) * L := by
  unfold sens
  rw [← pBlocks_card]
  congr 1
  ext j
  simp [mem_pBlocks, packParity_flip]

end
end Pulse

