import Positioning.Multiplicity.Prefix
import Positioning.Multiplicity.Sparse

/-!
Variation of private factors on detached intervals. For a fixed parameter,
the factors in D depend only on the letters in D, and every factor acts
in the corresponding private subgroup. We prove that the active-set
partition can be predicted by keeping just D and the active positions.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

def Quiet {I : Type*} (H : I → Subgroup G) (y : G) (a : I) :=
  ∀ d ∈ H a, transport d y = y

structure Variations (G I L Ω : Type*) [Group G] (k : ℕ) where
  privateGroup : I → Subgroup G
  old : Finset (Fin k) → L → Ω → G
  factors : Finset (Fin k) → Path I k → Ω → Path G k
  localize : ∀ D p z, (∀ i ∈ D, p i = z i) → ∀ ω t, p t = z t →
    factors D p ω t = factors D z ω t
  mem : ∀ D p ω t, factors D p ω t ∈ privateGroup (p t)

namespace Variations
variable {I Ω : Type*} {k : ℕ} (V : Variations G I L Ω k)
    {D R S : Finset (Fin k)} {z p : Path I k} {l : L}

open scoped Classical in
def active : Channel.Activity I L k := fun D l p =>
  univ.filter fun i => ¬∀ ω, Quiet V.privateGroup
    (state (V.old D l ω) (V.factors D p ω) i) (p i)

theorem inactive_iff (D : Finset (Fin k)) (l : L) (p : Path I k) (t : Fin k) :
    t ∉ V.active D l p ↔ ∀ ω, Quiet V.privateGroup
      (state (V.old D l ω) (V.factors D p ω) t) (p t) := by
  classical
  simp [active]

def fixed (D R : Finset (Fin k)) (z : Path I k) (ω : Ω) : Path G k :=
  fun i => if i ∈ R then V.factors D z ω i else 1

def allows (D R : Finset (Fin k)) (l : L) (z : Path I k) (t : Fin k) (a : I) : Prop :=
  ∀ ω, Quiet V.privateGroup (state (V.old D l ω) (V.fixed D R z ω) t) a

/-- Synchronization from the actual decisions, after omitting all earlier
inactive factors outside the fixed set. -/
theorem match_of_inactive (hd : D ⊆ R) (t : Fin k)
    (hi : ∀ i < t, i ∉ R → i ∉ V.active D l (blend R z p)) (ω : Ω) :
    state (V.old D l ω) (V.factors D (blend R z p) ω) t =
      state (V.old D l ω) (V.fixed D R z ω) t := by
  refine sync _ _ _ _ fun i hit he => ?_
  by_cases hr : i ∈ R
  · have hh := V.localize D (blend R z p) z (fun j hj => ite_eq_left (hd hj)) ω i (ite_eq_left hr)
    rw [fixed,ite_eq_left hr,hh,he]
  · have hh := (V.inactive_iff _ _ _ i).mp (hi _ hit hr) ω _ (V.mem D (blend R z p) ω i)
    rw [fixed,ite_eq_right hr,transport_one,hh,he]

/-- Conversely the prediction remains valid for arbitrary choices in
the allowed sets, even before imposing restrictions at later positions. -/
theorem match_of_allowed (hd : D ⊆ R) (t : Fin k)
    (hi : ∀ i < t, i ∉ R → V.allows D R l z i (p i)) (ω : Ω) :
    state (V.old D l ω) (V.factors D (blend R z p) ω) t =
      state (V.old D l ω) (V.fixed D R z ω) t := by
  refine sync _ _ _ _ fun i hit he => ?_
  by_cases hr : i ∈ R
  · have hh := V.localize D (blend R z p) z (fun j hj => ite_eq_left (hd hj)) ω i (ite_eq_left hr)
    rw [fixed,ite_eq_left hr,hh,he]
  · have hm := V.mem D (blend R z p) ω i
    rw [show blend R z p i = p i from ite_eq_right hr] at hm
    rw [he,hi i hit hr ω _ hm,fixed,ite_eq_right hr,transport_one]

def pattern (D S R : Finset (Fin k)) (l : L) (z : Path I k) : Prop :=
  ∀ t ∈ R, t ∉ S ↔ V.allows D R l z t (z t)

theorem predicts (hd : D ⊆ R) (hs : S ⊆ R) :
    V.active D l (blend R z p) = S ↔ V.pattern D S R l z ∧ ∀ t ∉ R, V.allows D R l z t (p t) := by
  constructor
  · intro h
    have hu (t : Fin k) : t ∉ S ↔ V.allows D R l z t (blend R z p t) := by
      rw [← h, inactive_iff, allows]
      have he := V.match_of_inactive (l := l) (z := z) (p := p) hd t
        (fun i _ hi => by rw [h]; exact fun ht => hi (hs ht))
      simp only [he]
    constructor
    · intro t ht; simpa [blend,ht] using hu t
    · intro t ht
      simpa [blend,ht] using (hu t).mp (fun h => ht (hs h))
  · rintro ⟨hr,ha⟩
    ext t
    apply not_iff_not.mp
    rw [V.inactive_iff]
    have he := V.match_of_allowed hd t (fun i _ => ha i)
    simp only [he]
    change V.allows D R l z t (blend R z p t) ↔ _
    by_cases ht : t ∈ R
    · simpa [blend,ht] using (hr t ht).symm
    · exact iff_of_true (by simpa [blend,ht] using ha t ht) (fun h => ht (hs h))

end Variations

end
end Multiplicity

