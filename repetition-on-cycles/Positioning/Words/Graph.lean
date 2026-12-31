import Positioning.Words.PrivateGroup
import Positioning.Cayley.Thinning

/-!
The two graph conclusions on the actual finite group for any prime
and rank at which the right-regular comparison succeeds.
-/
namespace Multiplicity.Words.Construction
open Cayley MultiplicityAudit MultiplicityAudit.Graph MultiplicityAudit.Thinning
open scoped Classical
noncomputable section

variable (M n p : ℕ) [Fact p.Prime]

abbrev Γ := ↥(subgroup M n p)
abbrev graphOf := graph (generating M n p)

variable [NeZero n]

theorem graph_cycle (hM : 0 < M) (hp : 2*M < p) :
    (graphOf M n p).Connected ∧
    ∃ C : (graphOf M n p).EdgeLabeling (Label n p), Repetition C M := by
  have hm := minimal_generated M n p hM hp
  exact ⟨connected hm.toDirections (generated _ _ _),
    color hm.toDirections,(minimal_graph hm.toDirections M).mp hm⟩

theorem independence (hM : 0 < M) (hp : 2*M < p) (hn : n ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (hη : 0 < η) (hsmall : δ < η^3) (hc : Bound M n p δ) :
    ((graphOf M n p).indepNum : ℝ) < η * Fintype.card (Γ M n p) := by
  have := alphabet_nonempty n p hn
  have he := regular_compares (generator M n p) (H M n p)
    (left_mem M n p) (fun _ => rfl) hc
  exact (finite_graph (generator M n p) SemidirectProduct.equivProd _
    (minimal_ambient M n p hM hp) hd hη hsmall he).2.2

def Both (M n p k : ℕ) [Fact p.Prime] (η : ℝ) : Prop :=
  Subgroup.closure (Set.range (generating M n p)) = ⊤ ∧
  Cayley.Minimal M (generating M n p) ∧ (graphOf M n p).Connected ∧
  ((graphOf M n p).indepNum : ℝ) < η * Fintype.card (Γ M n p) ∧
  (k : ℕ∞) ≤ (graphOf M n p).chromaticNumber ∧
  ∃ (D : SimpleGraph (Γ M n p)) (C : D.EdgeLabeling (Label n p)),
    D ≤ graphOf M n p ∧ Proper C ∧ Repetition C M ∧
    (D.indepNum : ℝ) < η * Fintype.card (Γ M n p) ∧ (k : ℕ∞) ≤ D.chromaticNumber

theorem both (hM : 0 < M) (hp : 2*M < p) (hn : n ≤ p)
    {δ η : ℝ} (hd : 0 ≤ δ) (hη : 0 < η) {k : ℕ} (hk : 0 < k)
    (hsmall : δ < (min η (k:ℝ)⁻¹ ^ 2 / 64)^3) (hc : Bound M n p δ) :
    Both M n p k η := by
  let t := min η (k:ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hk' : t ≤ (k:ℝ)⁻¹ := min_le_right _ _
  have ht' : t ≤ 1 := hk'.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  have hi := independence M n p hM hp hn hd (by positivity : 0 < t^2/64) hsmall hc
  have hm := minimal_generated M n p hM hp
  obtain ⟨D,C,hsub,hpr,hr,ha⟩ := thin hm ht ht' hi.le
  have hb : ((graphOf M n p).indepNum : ℝ) < t * Fintype.card (Γ M n p) :=
    hi.trans_le (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))
  have hη' := mul_le_mul_of_nonneg_right (show t ≤ η from min_le_left _ _)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Γ M n p)))
  have ht'' := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) (Fintype.card (Γ M n p)))
  exact ⟨generated _ _ _,hm,(graph_cycle M n p hM hp).1,hb.trans_le hη',
    Thinning.chromatic _ hk (hb.trans_le ht''),D,C,hsub,hpr,hr,ha.trans_le hη',
    Thinning.chromatic _ hk (ha.trans_le ht'')⟩

end
end Multiplicity.Words.Construction

