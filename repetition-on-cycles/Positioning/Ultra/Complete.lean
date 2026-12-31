import Positioning.Ultra.Inner
import Mathlib.Topology.MetricSpace.Cauchy

/-! Countable diagonal selection and completeness of the prime limit. -/
namespace Multiplicity.Ultra
open Filter Topology Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section


theorem realize {V : ℕ → Type} [∀ i, Nonempty (V i)] (P : ℕ → (i : ℕ) → V i → Prop)
    (h : ∀ n : ℕ, ∀ᶠ i in along, ∃ v, ∀ t ≤ n, P t i v) :
    ∃ f : ∀ i, V i, ∀ t, ∀ᶠ i in along, P t i (f i) := by
  let Q (i n : ℕ) := ∃ v, ∀ t ≤ n, P t i v
  let m i := Nat.findGreatest (Q i) i
  have he (i : ℕ) : ∃ v, Q i (m i) → ∀ t ≤ m i, P t i v := by
    by_cases hh : Q i (m i)
    · exact ⟨hh.choose,fun _ => hh.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun h' => (hh h').elim⟩
  choose f hf using he
  refine ⟨f,fun t => ?_⟩
  filter_upwards [h t,late (eventually_ge_atTop t)] with i hi hi'
  exact hf i (Nat.findGreatest_spec hi' (show Q i t from hi)) t
    (Nat.le_findGreatest hi' (show Q i t from hi))

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {f g : ∀ i, E i}

instance complete : CompleteSpace (Space E) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  let e (t : ℕ) : ℝ := 1/(t+1:ℝ)
  have he (t : ℕ) : 0 < e t := by unfold e; positivity
  choose M hM using fun t => Metric.cauchySeq_iff.mp hx (e t) (he t)
  let P (t : ℕ) (i : ℕ) (v : E i) := ‖rep (x (M t)) i - v‖ ≤ e t
  have hh (n : ℕ) : ∀ᶠ i in along, ∃ v, ∀ t ≤ n, P t i v := by
    let j := (range (n+1)).sup M
    have hu : ∀ᶠ i in along, ∀ t ∈ range (n+1), P t i (rep (x j) i) := by
      apply (eventually_all_finset _).mpr
      intro t ht
      have hw : M t ≤ j := Finset.le_sup ht
      have hk := hM t (M t) le_rfl j hw
      rw [dist_eq_norm] at hk
      exact (((represents _).sub (represents _)).norm.eventually_lt_const hk).mono fun _ h => h.le
    exact hu.mono fun i hi => ⟨_,fun t ht => hi t (mem_range.mpr (by omega))⟩
  obtain ⟨y,hy⟩ := realize P hh
  have hb : Bdd y := by
    obtain ⟨c,hc⟩ := (represents (x (M 0))).bdd
    refine ⟨c+e 0,?_⟩
    filter_upwards [hc,hy 0] with i hi hi'
    have hz := norm_sub_le (rep (x (M 0)) i) (rep (x (M 0)) i - y i)
    rw [sub_sub_cancel] at hz
    exact hz.trans (add_le_add hi hi')
  refine ⟨mk y hb,Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨t,ht⟩ := exists_nat_one_div_lt (half_pos hε)
  change e t < ε/2 at ht
  refine ⟨M t,fun n hn => ?_⟩
  have hw : dist (x (M t)) (mk y hb) ≤ e t := by
    rw [dist_eq_norm]
    exact ((represents _).sub (Lift.mk _ _)).norm_le (hy t)
  exact lt_of_le_of_lt (dist_triangle _ (x (M t)) _) (by linarith [hM t n hn (M t) le_rfl])

end
end Multiplicity.Ultra

