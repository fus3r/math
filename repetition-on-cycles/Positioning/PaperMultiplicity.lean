import Positioning.DHY
import Positioning.Adjacency.Original

/-!
The simultaneous quantifiers in multiplicity.tex, for the original construction.
Use the distinct-spectrum alphabet on one generated group. A surviving
set of generators is allowed to give a disconnected spanning graph.
The last assertion spells out the average over the actual neighbor set.
-/
namespace MultiplicityAudit.Paper
open Multiplicity Multiplicity.Words.Construction AlphabetCut Cayley
open scoped BigOperators Classical
noncomputable section

def AfterDeletion {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    (s : I → G) (M : ℕ) (δ : ℝ) : Prop :=
  Function.Injective s ∧
  (∃ h : Directions s, Graph.Repetition (Graph.color h) M) ∧
  (∃ a : ℝ, IsLeast {x : ℝ | ∃ f : G → ℝ, f ≠ 0 ∧ ∀ g,
    (𝔼 b : (SimpleGraph.mulCayley (Set.range s)).neighborSet g, f b) = x * f g} a ∧
    -δ ≤ a ∧ a ≤ 0) ∧
  ((SimpleGraph.mulCayley (Set.range s)).indepNum : ℝ) ≤ δ / (1 + δ) * Fintype.card G

theorem interpret {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
    {s : I → G} {M : ℕ} {δ : ℝ} (h : Adjacency.Retained s M δ) :
    AfterDeletion s M δ := by
  refine ⟨MultiplicityAudit.distinct h.1.toDirections, ⟨h.1.toDirections,
    (Graph.minimal_graph h.1.toDirections M).mp h.1⟩, ?_, h.2.2⟩
  obtain ⟨a,ha,hl,hr⟩ := h.2.1
  refine ⟨a,?_,hl,hr⟩
  unfold Adjacency.spectrum Adjacency.neighbors Graph.graph at ha
  convert ha using 9
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- All conclusions occur simultaneously, with arbitrary positive targets.
The prime threshold can depend on the rank. -/
theorem simultaneous {M k : ℕ} (hM : 0 < M) (hk : 0 < k)
    {η ρ δ : ℝ} (hη : 0 < η) (hρ : 0 < ρ) (hd : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∀ n ≥ r, 6 ∣ n → ∃ P : ℕ, n ≤ P ∧ 2*M < P ∧
      ∀ p ≥ P, ∀ [Fact p.Prime],
        Nonempty (Letters n p) ∧ OnPaperLabels M n p k η ∧
        Function.Injective (colorStep M n p) ∧
        (∀ i, colorStep M n p i ≠ (colorStep M n p i)⁻¹) ∧
        (∃ h : Directions (colorStep M n p), Graph.Repetition (Graph.color h) M) ∧
        ∀ A : Finset (Letters n p × K n p),
          ρ * Fintype.card (Letters n p × K n p) ≤ (A.card : ℝ) →
          AfterDeletion (fun i : A => colorStep M n p i) M δ := by
  let t := (min η (k:ℝ)⁻¹ ^ 2 / 64)^3
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨r, hr⟩ := Transfer.comparison M (t/2) (by positivity)
  obtain ⟨r', hr'⟩ := Adjacency.original hM hρ hd
  refine ⟨max 1 (max r r'), by omega, fun n hn h6 => ?_⟩
  have : NeZero n := NeZero.of_pos (by omega)
  obtain ⟨P, hP⟩ := hr n (by omega) h6
  obtain ⟨P', hP'⟩ := hr' n (by omega) h6
  refine ⟨max (max n (2*M+1)) (max P P'), by omega, by omega, fun p hp _ => ?_⟩
  obtain ⟨hL,hA⟩ := hP' p (by omega)
  let : Nonempty (Letters n p) := hL
  have hg := packed_both M n p hM (by omega) (by omega) (by positivity : 0 ≤ t/2)
    hη hk (half_lt_self ht) (hP p (by omega))
  have hm := hg.2.1
  refine ⟨hL,hg,MultiplicityAudit.distinct hm.toDirections,Adjacency.oriented_label hM (by omega),
    ⟨hm.toDirections,(Graph.minimal_graph hm.toDirections M).mp hm⟩,?_⟩
  intro A h
  apply interpret (hA A ?_)
  exact (le_div_iff₀ (by positivity)).mpr h

end
end MultiplicityAudit.Paper
