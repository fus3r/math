import Positioning.Layers.Model
import Positioning.Layers.Include
import Positioning.LocalMix.Rank
import Positioning.Words.Mixing

/-!
The finite model at a single prime in §§3–5. The dimension, nilpotence
bound and subgroup rank bound are fixed during the prime limit.
-/
namespace Multiplicity
open Layers Subgroup Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section

variable {G K E B I J L : Type} [Group G] [Group K] [Fintype G] [Fintype K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p d n r : ℕ}

structure Stage (p d n r : ℕ) (κ : K →* G) (U : Subgroup G) (π : Rep G E) : Prop where
  prime : p.Prime
  faithful : ∀ k, κ k ∈ U → k = 1
  byPrime : ByPrime K p
  stable : ∀ k, κ k ∈ normalizer (U : Set G)
  short : LocalMix.Short U p d
  size : Nat.card U ≤ p^r
  rigid : ∀ x ∈ U, x ∈ differences κ x
  orbit : ∀ x ∈ U, ∀ v : E,
    ‖avg (fun k => π (conj G (κ k) x) v) - LocalMix.proj π (rotations κ x) v‖ ≤
      LocalMix.loss p (Words.noise p n d) d * ‖v‖

namespace Stage
variable {κ : K →* G} {U : Subgroup G} {π : Rep G E}
  (S : Stage p d n r κ U π) {D H : Subgroup G}
include S

theorem injective : Function.Injective κ := by
  intro k l he
  apply inv_mul_eq_one.mp
  apply S.faithful
  rw [map_mul,map_inv,he,inv_mul_cancel]
  exact U.one_mem

theorem rotated {x : G} (hx : x ∈ U) : rotations κ x ≤ U := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨k,rfl⟩
  exact (mem_normalizer_iff.mp (S.stable k) _).mp hx

theorem strict (hh : H ≤ U) (hd : D < H) : LocalMix.rank p D < LocalMix.rank p H := by
  let _ : Fact p.Prime := ⟨S.prime⟩
  exact S.short.strict hh hd

theorem bounded (hd : D ≤ U) : LocalMix.rank p D ≤ r := by
  let _ : Fact p.Prime := ⟨S.prime⟩
  exact LocalMix.rank_bound S.size hd

theorem join [FiniteDimensional ℝ E] (hd : D ≤ U) (hh : H ≤ U) (x : E) :
    ‖LocalMix.proj π D (LocalMix.proj π H x) - LocalMix.proj π (D ⊔ H) x‖ ≤
      LocalMix.loss p 0 d * ‖x‖ := by
  let _ : Fact p.Prime := ⟨S.prime⟩
  exact LocalMix.intersection π S.short hd hh x
end Stage

end
end Multiplicity

