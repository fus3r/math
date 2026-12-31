import Positioning.Words.OrbitBias

/-!
Both uniform estimates of multiplicity.tex §3 on the actual word
subgroups. The parameter L bounds the word length for the chosen
label set. Each error tends to zero at fixed n and L.
-/
namespace Multiplicity.Words
open Differences
open scoped Classical BigOperators
noncomputable section

variable {N I : Type*} [Fintype N] [DecidableEq N] {m p L : ℕ} [Fact p.Prime]

variable [DecidableEq I] {s : Finset I} {x y : Space m I N p}

open Elimination ZMod

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (π : Rep (Space m I N p) E)

def noise (p n L : ℕ) := cost p (orbitDegree n L+1)

omit [Fintype N] [DecidableEq N] in
theorem projection_product (hp : L < p) (hL : (m+1)^s.card ≤ L)
    {A B : Subgroup (Space m I N p)} [Fintype A] [Fintype B] [Fintype ↥(A ⊔ B)]
    (ha : A ≤ letters m s N p) (hb : B ≤ letters m s N p) (v : E) :
    ‖LocalMix.proj π A (LocalMix.proj π B v) - LocalMix.proj π (A ⊔ B) v‖ ≤
      LocalMix.loss p 0 L * ‖v‖ :=
  LocalMix.intersection π ((length_le hL).short hp) ha hb v

variable [Finite I] (R : Room N p L) (hL : (m+1)^s.card ≤ L)
    (hx : x ∈ letters m s N p) [Fintype (orbitSpan x)]
include R hL hx

theorem orbit_bias : LocalMix.Bias (G := ↥(orbitSpan x)) p (inside (orbitMap x)) (noise p (Fintype.card N) L) := by
  refine LocalMix.of_nonzero (cost_pos _ _) fun χ hχ hne => ?_
  let f := fun g => stdAddChar (χ (inside (orbitMap x) g))
  have he (w : Domain N (ZMod p)) : (𝔼 g, f (chart w * g)) = 𝔼 g, f g :=
    Fintype.expect_equiv (Equiv.mulLeft _) _ _ (fun _ => rfl)
  have ht : (𝔼 g, f g) = 𝔼 g, 𝔼 w, f (chart w * g) := by
    rw [Finset.expect_comm]
    simp only [he,Fintype.expect_const]
  change ‖𝔼 g, f g‖ ≤ _
  rw [ht]
  exact (LocalMix.norm_avg _).trans (expect_bound (chart_bound R hL hx hχ hne))

theorem orbit_operator (v : E) :
    ‖avg (fun g => π (rotate m I N p g x) v) - LocalMix.proj π (orbitSpan x) v‖ ≤
      LocalMix.loss p (noise p (Fintype.card N) L) L * ‖v‖ := by
  have hh := (orbit_length hL hx).short R.length
  have hb := orbit_bias R hL hx
  have he := LocalMix.operator (G := ↥(orbitSpan x)) (π.comp (orbitSpan x).subtype)
    hh.subtype hb hh.nilpotent v
  exact he

omit R hL hx in
open Filter Topology in
theorem mixing_limit (n L : ℕ) :
    Tendsto (fun p => LocalMix.loss p 0 L) atTop (𝓝 0) ∧
    Tendsto (fun p => LocalMix.loss p (noise p n L) L) atTop (𝓝 0) :=
  ⟨LocalMix.loss_limit tendsto_id tendsto_const_nhds L,
    LocalMix.loss_limit tendsto_id (cost_limit tendsto_id _) L⟩

end
end Multiplicity.Words
