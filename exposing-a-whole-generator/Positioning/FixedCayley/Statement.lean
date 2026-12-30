import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.Linarith

/-!
Equivalent formulations of the bound in Theorem 1 of the accompanying paper.
The target allows any positive absolute constant. The proof in
`Main.lean` also gives the displayed constant 2.
-/

namespace FixedAudit
open Filter Topology
open scoped InnerProductSpace
noncomputable section

section Blocks
variable {G E : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {k : ℕ}

local instance completeFD (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : CompleteSpace V := FiniteDimensional.complete ℂ V

/-- A representation with a specified invariant complex inner product. -/
def Unitary (π : Representation ℂ G E) : Prop :=
  ∀ (g : G) (x y : E), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ

abbrev op (π : Representation ℂ G E) (g : G) : E →L[ℂ] E :=
  LinearMap.toContinuousLinearMap (π g)

theorem inv_eq_adjoint {π : Representation ℂ G E} (h : Unitary π) (g : G) :
    op π g⁻¹ = star (op π g) := by
  ext x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  change ⟪y, π g⁻¹ x⟫_ℂ = ⟪π g y, x⟫_ℂ
  simpa only [π.self_inv_apply] using (h g y (π g⁻¹ x)).symm

/-- The unnormalized adjacency sum, including multiplicity of repeated letters. -/
def adjacency (π : Representation ℂ G E) (g : Fin k → G) : E →L[ℂ] E :=
  ∑ i, (op π (g i) + star (op π (g i)))

theorem adjacency_apply {π : Representation ℂ G E} (h : Unitary π) (g : Fin k → G) (x : E) :
    adjacency π g x = ∑ i, (π (g i) x + π (g i)⁻¹ x) := by
  simp only [adjacency, sum_apply, add_apply,
    ← inv_eq_adjoint h]
  rfl

theorem selfAdjoint (π : Representation ℂ G E) (g : Fin k → G) :
    IsSelfAdjoint (adjacency π g) := by
  simp only [isSelfAdjoint_iff, adjacency, star_sum, star_add, star_star, add_comm]

/-- Every representation is tested on this one tuple. -/
def Good (g : Fin k → G) (b : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ G V), π.IsIrreducible → ¬π.IsTrivial → Unitary π →
      ‖adjacency π g‖ ≤ b

/-- Witnesses for either sign of the failure live inside a single sample event. -/
def Outlier (g : Fin k → G) (b : ℝ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℂ V)
    (_ : FiniteDimensional ℂ V) (π : Representation ℂ G V),
    π.IsIrreducible ∧ ¬π.IsTrivial ∧ Unitary π ∧ ∃ x : V,
      b < (adjacency π g).rayleighQuotient x ∨ (adjacency π g).rayleighQuotient x < -b

theorem good_iff (g : Fin k → G) (b : ℝ) : Good g b ↔ ¬ Outlier g b := by
  constructor
  · rintro hg ⟨V, h1, h2, h3, π, hirr, hnt, hu, x, hx⟩
    have hh := abs_le.mp (((adjacency π g).rayleighQuotient_le_norm x).trans
      (hg V π hirr hnt hu))
    exact hx.elim (not_lt.mpr hh.2) (not_lt.mpr hh.1)
  · intro hn V h1 h2 h3 π hirr hnt hu
    rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient (adjacency π g)
      (selfAdjoint π g).isSymmetric]
    apply ciSup_le
    intro x
    apply abs_le.mpr
    constructor
    · exact le_of_not_gt fun h => hn ⟨V,h1,h2,h3,π,hirr,hnt,hu,x,Or.inr h⟩
    · exact le_of_not_gt fun h => hn ⟨V,h1,h2,h3,π,hirr,hnt,hu,x,Or.inl h⟩

end Blocks

/-- The exponent is a negative real number. Both constants precede the choice of k. -/
def edge (C : ℝ) (k : ℕ) : ℝ :=
  2 * Real.sqrt (2 * (k : ℝ) - 1) + C * (k : ℝ) ^ (-(1/2 : ℝ) - 1/4000)

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p:ℕ)) := ⟨p.property⟩
local instance primeNZ (p : Nat.Primes) : NeZero (p:ℕ) := ⟨p.property.ne_zero⟩

abbrev SL (p : Nat.Primes) := Matrix.SpecialLinearGroup (Fin 2) (ZMod (p:ℕ))
abbrev Sample (p : Nat.Primes) (k : ℕ) := Fin k → SL p

theorem sample_card (p : Nat.Primes) (k : ℕ) :
    Fintype.card (Sample p k) = Fintype.card (SL p) ^ k := by
  simp only [Sample, Fintype.card_fun, Fintype.card_fin]

open scoped Classical in
def fraction {Ω : Type} [Fintype Ω] (event : Ω → Prop) : ℝ :=
  ((Finset.univ.filter event).card : ℝ) / Fintype.card Ω

def success (C : ℝ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  fraction fun g : Sample p k => Good g (edge C k)

def failure (C : ℝ) (k : ℕ) (p : Nat.Primes) : ℝ :=
  fraction fun g : Sample p k => Outlier g (edge C k)

theorem complement (C : ℝ) (k : ℕ) (p : Nat.Primes) :
    success C k p + failure C k p = 1 := by
  classical
  simp only [success, failure, good_iff, fraction, ← add_div, ← Nat.cast_add]
  rw [add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

def growingPrimes : Filter Nat.Primes :=
  Filter.comap (fun p : Nat.Primes => (p : ℕ)) atTop

theorem prime_filter_nonempty : growingPrimes.NeBot := by
  rw [growingPrimes, Filter.comap_neBot_iff]
  intro s hs
  obtain ⟨n,hn⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes n
  exact ⟨⟨p,h⟩,hn p hp⟩

/-- The fixed-degree bound with an existential absolute constant. -/
def Target : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    Tendsto (success C k) growingPrimes (𝓝 1)

/-- An explicit formulation as a joint count of either-sign outliers. -/
def CountingTarget : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : Nat.Primes, p₀ ≤ (p:ℕ) → failure C k p < ε

theorem tendsto_iff (C : ℝ) (k : ℕ) :
    Tendsto (success C k) growingPrimes (𝓝 1) ↔
      ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : Nat.Primes, p₀ ≤ (p:ℕ) → failure C k p < ε := by
  have hd (p : Nat.Primes) : dist (success C k p) 1 = failure C k p := by
    have h : 0 ≤ failure C k p :=
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [dist_comm, Real.dist_eq, show 1 - success C k p = failure C k p by
      linarith [complement C k p], abs_of_nonneg h]
  simp only [Metric.tendsto_nhds, hd, growingPrimes, Filter.eventually_comap,
    Filter.eventually_atTop]
  constructor
  · intro h ε he
    obtain ⟨n,hn⟩ := h ε he
    exact ⟨n,fun p hp => hn p hp p rfl⟩
  · intro h ε he
    obtain ⟨n,hn⟩ := h ε he
    exact ⟨n,fun _ hp p heq => hn p (heq ▸ hp)⟩

theorem target_iff : Target ↔ CountingTarget := by
  simp only [Target, CountingTarget, tendsto_iff]

end
end FixedAudit
