import Positioning.Multiplicity.Boxes

/-!
Summing the slot partition and then the original distribution of fixed
letters. Only the additive error depends on the number of cells.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Channel
variable {I : Type*} {k : ℕ} [DecidableEq I] (U : Channel G I)

variable [Fintype L] [Fintype I] (ρ : Rep G E) {Y : L → G}
    {rev : Equiv.Perm I} {quiet : G → I → Prop}
    {f : L → Path I k → ℝ} {R : Finset (Fin k)} {z : Path I k}

def bucket (D : ∀ l, U.Box rev quiet (Y l) (f l) R z)
    (c : L → ℝ) (s : Path (Finset I) k) (l : L) : ℝ :=
  if (D l).pool = s then c l * (D l).scale else 0

def sectionOut (Y : L → G) (f : L → Path I k → ℝ) (R : Finset (Fin k))
    (z : Path I k) (c : L → ℝ) (x : E) :=
  avg fun l => c l • avg fun p => f l (blend R z p) • ρ ((U.route (blend R z p))⁻¹ * Y l) x

theorem section_eq (D : ∀ l, U.Box rev quiet (Y l) (f l) R z)
    (c : L → ℝ) (x : E) :
    U.sectionOut ρ Y f R z c x =
      ∑ s, product ρ (U.stages R z s) (orbit ρ Y (U.bucket D c s) x) := by
  rw [sectionOut,split_avg (fun l => (D l).pool)]
  refine sum_congr rfl fun s _ => ?_
  rw [U.product_orbit]
  refine avg_congr fun l => ?_
  by_cases h : (D l).pool = s
  · subst s
    simp only [bucket,ite_true,← avg_smul]
    refine avg_congr fun p => ?_
    rw [(D l).value,mul_smul,mul_smul]
  · simp [bucket,h]

variable [Nonempty I] [Nonempty L] {r σ : ℝ} {m : ℕ}

theorem cells (D : ∀ l, U.Box rev quiet (Y l) (f l) R z)
    (hr : 0 < r) (hr' : r ≤ 1) (hσ : 0 ≤ σ) (hU : U.Reversal rev)
    (hp : U.Damped ρ rev quiet Y k (2^m) (r^(2^m)*σ))
    {c : L → ℝ} (hc : Mask Y c) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖U.sectionOut ρ Y f R z c x‖ ≤
      r^#Rᶜ + Fintype.card (Path (Finset I) k) * (k * σ) := by
  rw [U.section_eq ρ D]
  have hw (l : L) : |c l * (D l).scale| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc.1 _)).trans (D l).bound
  calc
    _ ≤ ∑ s, (r^#Rᶜ * (𝔼 l, |U.bucket D c s l|) + k * σ) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
      by_cases hs : ∃ l, (D l).pool = s
      · obtain ⟨l,hl⟩ := hs
        refine U.cell ρ hr hr' hσ hU hp ⟨fun a => ?_,fun a ha => ?_⟩ hx
          (by rw [← hl]; exact (D l).closed) ?_
        · unfold bucket; split; apply hw; simp
        · simp [bucket,hc.2 _ ha]
        · intro a ha
          unfold bucket at ha
          split at ha
          · rename_i he
            rw [← he]; exact (D a).silent (right_ne_zero_of_mul ha)
          · exact (ha rfl).elim
      · push Not at hs
        have h0 : U.bucket D c s = fun _ => 0 := funext fun l => ite_eq_right (hs l)
        rw [h0]
        simp only [product,orbit,zero_smul,avg_zero,map_zero,smul_zero,norm_zero,abs_zero,
          Fintype.expect_const,mul_zero,zero_add]
        positivity
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,sum_const, card_univ,nsmul_eq_mul]
      have he : (∑ s, (𝔼 l, |U.bucket D c s l|)) = 𝔼 l, |c l * (D l).scale| := by
        simpa [bucket,apply_ite abs] using
          split_mass (fun l => (D l).pool) (fun l => |c l * (D l).scale|)
      rw [he]
      exact add_le_add_left (mul_le_of_le_one_right (by positivity) (expect_bound hw)) _

theorem boxes (hD : ∀ z l, Nonempty (U.Box rev quiet (Y l) (f l) R z))
    (hr : 0 < r) (hr' : r ≤ 1) (hσ : 0 ≤ σ) (hU : U.Reversal rev)
    (hp : U.Damped ρ rev quiet Y k (2^m) (r^(2^m)*σ))
    {c : L → ℝ} (hc : Mask Y c) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖U.out ρ Y f c x‖ ≤
      r^#Rᶜ + Fintype.card (Path (Finset I) k) * (k * σ) := by
  have he : U.out ρ Y f c x = avg (fun z => U.sectionOut ρ Y f R z c x) := by
    unfold sectionOut
    rw [avg_comm]
    refine avg_congr fun l => ?_
    rw [avg_smul,resample R]
  rw [he]
  exact avg_bound fun z => U.cells ρ (fun l => Classical.choice (hD z l)) hr hr' hσ hU hp hc hx

end Channel

end
end Multiplicity

