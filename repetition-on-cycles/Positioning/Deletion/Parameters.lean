import Positioning.Deletion.Expander

/-! Arrange all finite parameters before taking the prime limit. -/
namespace Multiplicity.Deletion
open Finset Models Quasirandom
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


open Filter Words Selection

def eta (L p : ℕ) := 2 * LocalMix.loss p 0 L

theorem eta_nonneg (L p : ℕ) : 0 ≤ eta L p :=
  mul_nonneg (by norm_num) (Real.sqrt_nonneg _)

theorem error_limit (L m : ℕ) (ε : ℝ) :
    Tendsto (fun p : ℕ => error ε (1 / (↑(p-1):ℝ)) (eta L p) m)
      atTop (nhds (Real.sqrt ε)) := by
  have hh : Tendsto (fun p : ℕ => 1 / (↑(p-1):ℝ)) atTop (nhds 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1)).inv_tendsto_atTop
  have he : Tendsto (fun p => eta L p) atTop (nhds 0) := by
    simpa only [eta,mul_zero] using ((mixing_limit 0 L).1.const_mul 2)
  have ht := ((tendsto_const_nhds (x := ε)).add hh).sqrt.add ((he.const_mul 4).const_mul (m:ℝ))
  simpa only [error,add_zero,mul_zero] using ht

def Sample (G : Type) [Group G] [Fintype G] (η δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (s : I → G) (ε r : ℝ),
    Small G r ∧ Both s ε ∧ 0 ≤ ε ∧ error ε r η (Fintype.card I) ≤ δ

theorem sample {n : ℕ} (hn : 3 ≤ n) (h6 : 6 ∣ n) (L : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Sample (Construction.K n p) (eta L p) δ := by
  let ε := (δ/2)^2
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨I,fi,ni,h⟩ := expander he (by omega : 0 < n) h6
  have hs : Real.sqrt ε < δ := by
    unfold ε
    rw [Real.sqrt_sq (by positivity : 0 ≤ δ/2)]
    linarith
  filter_upwards [h,(error_limit L (Fintype.card I) ε).eventually_lt_const hs] with p hp hu
  intro _
  obtain ⟨s,hb⟩ := hp
  exact ⟨I,fi,ni,s,ε,_,Quasirandom.small (by rw [Fintype.card_fin]; exact hn),hb,he.le,hu.le⟩

end
end Multiplicity.Deletion

