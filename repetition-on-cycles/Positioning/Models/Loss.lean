import Positioning.Models.Sample

/-! A bound for the mass crossing any bad endpoint. Representatives
of a finite set of distinct types are simultaneously distinct on a
set in the ultrafilter. -/
namespace Multiplicity.Models
open Ultra Filter Topology Finset Subgroup
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

open Tower Layers
variable {A F J L : Type} [Fintype A] [Fintype F] [Fintype J] {ε : ℝ} {T : Tower}

def error (J : Type) [Fintype J] (ε : ℝ) :=
  loss ε 0 (ε*2 + 1/Fintype.card J) 0

theorem limit_loss (T : Tower) (J : Type) [Fintype J] (ε : ℝ) (N : ℕ) :
    Tendsto (fun i => loss ε (1/T.p i) (Family.rate J ε (T.p i)) N) along (𝓝 (error J ε)) := by
  have hp : Tendsto (fun i => 1/(T.p i : ℝ)) along (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_natCast_atTop_atTop (R := ℝ)).comp T.grows).inv_tendsto_atTop
  have hr : Tendsto (fun i => Family.rate J ε (T.p i)) along (𝓝 (ε*2 + 1/Fintype.card J)) := by
    simpa only [Family.rate,mul_zero,add_zero] using
      (((hp.const_mul 2).const_add ε).mul_const 2).add_const (1/(Fintype.card J:ℝ))
  simpa only [error,loss,zero_mul,add_zero] using
    ((((hp.mul_const ((N:ℝ)^2)).const_add ε).add hr).sqrt.add (hr.sqrt.const_mul 2))

theorem separate (s : Finset T.Tag) :
    ∀ᶠ i in along, Set.InjOn (fun b : T.Tag => data b i) s := by
  have h : ∀ᶠ i in along, ∀ b ∈ s, ∀ c ∈ s, data b i = data c i → b = c := by
    refine (eventually_all_finset _).mpr fun b _ => (eventually_all_finset _).mpr fun c _ => ?_
    by_cases he : b = c
    · exact .of_forall fun _ _ => he
    exact (tag_ne he).mono fun _ hn e => (hn e).elim
  exact h.mono fun _ hi b hb c hc => hi b hb c hc

namespace Sample
variable (W : Sample T A F J L ε)
variable [Nonempty A] [Nonempty F] [Nonempty J]

theorem eventual_flow (s : Finset T.Tag) (w : T.Tag → ℝ) (hw : ∀ b, 0 ≤ w b)
    (r : Idx A F J → T.Tag → T.Tag → ℝ) (hr : ∀ j b c, |r j b c| ≤ w b * w c)
    (h : ∀ j b, b ∈ s → ∀ c ∈ s, r j b c ≠ 0 →
      (∀ᶠ i in along, move _ (W.letter j i) (data b i) = data c i) ∧ ¬T.Stable (data c)) :
    ∀ᶠ i in along, |𝔼 j, ∑ b ∈ s, ∑ c ∈ s, r j b c| ≤
      loss ε (1/T.p i) (Family.rate J ε (T.p i)) s.card * ∑ b ∈ s, (w b)^2 := by
  have hh : ∀ᶠ i in along, ∀ j b, b ∈ s → ∀ c ∈ s, r j b c ≠ 0 →
      move _ (W.letter j i) (data b i) = data c i ∧ ¬Good (T.κ i) (data c i) := by
    refine eventually_all.mpr fun j => (eventually_all_finset _).mpr fun b hb =>
      (eventually_all_finset _).mpr fun c hc => ?_
    by_cases he : r j b c = 0
    · exact .of_forall fun _ hn => (hn he).elim
    obtain ⟨hm,hb'⟩ := h j b hb c hc he
    exact (hm.and (Ultra.neg.mp hb')).mono fun _ hi _ => hi
  filter_upwards [hh,separate s] with i hi hi'
  let _ := Fintype.ofFinite (Subgroup (T.G i))
  let z (b : T.Tag) := data b i
  have hb := (W.spans i).bound (W.s i) (T.stage i) W.nonneg (W.mix i)
    (move _) (spread s z w) (spread_pos _ _ _ hw)
  refine le_trans (spread_flow s z w _ _ r hw hr ?_) (hb.trans ?_)
  · intro j b hb c hc hn
    obtain ⟨hm,hg⟩ := hi j b hb c hc hn
    exact ⟨hm,Or.inr hg⟩
  · rw [spread_mass _ _ _ hi']
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
    apply add_le_add_left
    apply Real.sqrt_le_sqrt
    have hc := spread_card s z w
    gcongr

end Sample

end
end Multiplicity.Models

