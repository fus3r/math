import Positioning.Models.Bad

/-! A surviving letter has its full private group in the normalizer
and its mask does not vanish. This criterion applies to both signs. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}
namespace Sample
variable (W : Sample T A F J L ε)
variable {D : T.Place} {b c : T.Tag} {x y : T.Point}

def Normalizes (D : T.Place) (j : Picks A F J L) :=
  ∀ᶠ i in along, W.D i j ≤ normalizer (D i : Set (T.G i))

def Live (D : T.Place) (j : Picks A F J L) :=
  W.Normalizes D j ∧ ¬T.Below (W.H j) D

def Survives (D : T.Place) (l : L) :=
  W.Live D (.inr (l,false)) ∧ W.Live D (.inr (l,true))

theorem step_move {i : ℕ} (h : Good (T.κ i) (D i)) (j : Idx A F J) :
    move _ (W.letter j i) (D i) = D i ↔
      W.D i (.inl (pos j)) ≤ normalizer (D i : Set (T.G i)) := by
  change move _ (step (T.κ i) (W.s i) (W.u i) j) (D i) = D i ↔ _
  rcases j with ⟨⟨⟨a,_|_⟩,t⟩,k⟩
  · have he := step_flip (T.κ i) (W.s i) (W.u i) (((a,true),t),k)
    change step _ _ _ (((a,false),t),k) = _ at he
    rw [he,move_eq,Subgroup.inv_mem_iff,← move_eq,step,h.shift]
    exact (W.spans i).move_iff h _
  · rw [step,h.shift]
    exact (W.spans i).move_iff h _

theorem step_norm (hd : T.Stable D) {j : Idx A F J} (hj : W.Normalizes D (.inl (pos j))) :
    ∀ᶠ i in along, W.letter j i ∈ normalizer (D i : Set (T.G i)) :=
  (hd.and hj).mono fun _ h => move_eq.mp ((W.step_move h.1 j).mpr h.2)

theorem step_support (hb : T.Stable (data b)) (hc : T.Stable (data c))
    (hx : x ∈ piece b) (hy : y ∈ piece c) {j : Idx A F J}
    (h : ⟪T.act (W.letter j) x,y⟫ ≠ 0) : b = c ∧ W.Normalizes (data b) (.inl (pos j)) := by
  have hh := action_support (W.preserves j) hx hy h
  have he : ∀ᶠ i in along, data b i = data c i := by
    filter_upwards [hh,hb,hc,W.part_mem j] with i hi hi' hk hu
    change move _ (W.privateStep j i * T.κ i (W.base j.1 i)) _ = _ at hi
    rw [hi'.shift] at hi
    rw [← hi] at hk ⊢
    exact (hi'.fixed (T.stage i) hu hk).symm
  exact ⟨tag_eq.mpr he,((hh.and hb).and he).mono fun _ h =>
    (W.step_move h.1.2 j).mp (h.1.1.trans h.2.symm)⟩

theorem pair_norm (hd : T.Stable D) {l : L} (hl : W.Survives D l) :
    ∀ᶠ i in along, W.pair l i ∈ normalizer (D i : Set (T.G i)) := by
  filter_upwards [hd,hl.1.1,hl.2.1] with i hi hj hk
  exact move_eq.mp (((W.spans i).pair_move hi
    (show Sum.inr (l,false) ≠ (Sum.inr (l,true) : Picks A F J L) by simp)).mpr ⟨hj,hk⟩)

theorem pair_support (hb : T.Stable (data b)) (hc : T.Stable (data c))
    (hx : x ∈ piece b) (hy : y ∈ piece c) {l : L}
    (h : ⟪T.act (W.pair l) x,y⟫ ≠ 0) :
    b = c ∧ W.Normalizes (data b) (.inr (l,false)) ∧ W.Normalizes (data b) (.inr (l,true)) := by
  have hh := action_support (W.pair_mem l).preserves hx hy h
  have he : ∀ᶠ i in along, data b i = data c i := by
    filter_upwards [hh,hb,hc,W.pair_mem l] with i hi hi' hk hu
    rw [← hi] at hk ⊢
    exact (hi'.fixed (T.stage i) hu hk).symm
  refine ⟨tag_eq.mpr he,?_⟩
  have hn := ((hh.and hb).and he).mono fun i h =>
    ((W.spans i).pair_move h.1.2
      (show Sum.inr (l,false) ≠ (Sum.inr (l,true) : Picks A F J L) by simp)).mp
        (h.1.1.trans h.2.symm)
  exact ⟨hn.mono fun _ h => h.1,hn.mono fun _ h => h.2⟩

end Sample

end
end Multiplicity.Models

