import Positioning.FixedCayley.Main

open Filter Topology
local instance (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : CompleteSpace V := FiniteDimensional.complete ℂ V

open scoped Classical in
example : ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
    Tendsto (fun p : Nat.Primes =>
      letI : Fact (Nat.Prime (p:ℕ)) := ⟨p.property⟩
      letI : NeZero (p:ℕ) := ⟨p.property.ne_zero⟩
      let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod (p:ℕ))
      ((Finset.univ.filter fun g : Fin k → G =>
        ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
          (π : Representation ℂ G V), π.IsIrreducible → ¬π.IsTrivial →
          (∀ x y z, inner ℂ (π x y) (π x z) = inner ℂ y z) →
          ‖∑ i, (LinearMap.toContinuousLinearMap (π (g i)) +
            star (LinearMap.toContinuousLinearMap (π (g i))))‖ ≤
            2 * Real.sqrt (2 * (k : ℝ) - 1) + 2 * (k : ℝ) ^ (-(1/2 : ℝ) - 1/4000)).card : ℝ)
        / Fintype.card (Fin k → G))
      (Filter.comap (fun p : Nat.Primes => (p : ℕ)) atTop) (𝓝 1) :=
  FixedCayley.fixed_two
#print FixedAudit.Target
#check FixedCayley.fixed_two
#print axioms FixedCayley.fixed
#print axioms FixedCayley.fixed_two
#print axioms FixedCayley.fixed_regular
#print axioms FixedCayley.fixed_counting
