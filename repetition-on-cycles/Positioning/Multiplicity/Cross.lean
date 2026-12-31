import Positioning.Multiplicity.Hilbert

/-!
The same-slot calculation in multiplicity.tex §9. The right displacement is
kept through the comparison. The new test is a conjugate of a commutator
with a private element when the two paths have the same core.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

def transport (s y : G) := s⁻¹ * y * s

def nextTest (w s t y : G) :=
  w⁻¹ * (y⁻¹ * (s * t⁻¹) * y * (s * t⁻¹)⁻¹) * w

def nextWord (w s t : G) := w⁻¹ * s * t⁻¹ * w

theorem next_product (w s t y : G) :
    (s⁻¹ * y * w)⁻¹ * (t⁻¹ * y * w) = nextTest w s t y * nextWord w s t := by
  unfold nextTest nextWord; group

theorem next_ratio (w s t y : G) :
    nextTest w s t y =
      (s⁻¹ * w)⁻¹ * ((transport s y)⁻¹ * transport t y) * (s⁻¹ * w) := by
  unfold nextTest transport; group

theorem next_eq (w s t y : G) : nextTest w s t y = 1 ↔ transport s y = transport t y := by
  rw [next_ratio]
  constructor
  · intro h
    have he := congrArg (fun x => (s⁻¹*w) * x * (s⁻¹*w)⁻¹) h
    rw [← mul_assoc _ (_ * _) _, mul_inv_cancel_right, mul_inv_cancel_left,
      mul_one, mul_inv_cancel] at he
    exact inv_mul_eq_one.mp he
  · intro he
    rw [he, inv_mul_cancel, mul_one, inv_mul_cancel]

theorem same_core {K : Type*} [Group K] (π : G →* K) {s t : G} (h : π s = π t) :
    s*t⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, h]

open scoped Classical in
def score (ρ : Rep G E) (u v : E) (w y : G) : ℝ :=
  if y = 1 then 0 else |⟪u, ρ (y*w) v⟫|

theorem score_nonneg (ρ : Rep G E) (u v : E) (w y : G) : 0 ≤ score ρ u v w y := by
  unfold score; split <;> simp

@[simp] theorem score_one (ρ : Rep G E) (u v : E) (w : G) : score ρ u v w 1 = 0 :=
  ite_eq_left rfl

theorem score_le (ρ : Rep G E) {u v : E} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (w y : G) :
    score ρ u v w y ≤ 1 := by
  unfold score
  split
  · exact zero_le_one
  exact action_bound _ _ hu hv

def Mask (Y : L → G) (c : L → ℝ) : Prop :=
  (∀ l, |c l| ≤ 1) ∧ ∀ l, Y l = 1 → c l = 0

def testMean [Fintype L] (ρ : Rep G E) (u v : E) (w : G) (Y : L → G) :=
  𝔼 l, score ρ u v w (Y l)

theorem score_mask [Fintype L] (ρ : Rep G E) (u v : E) (w : G) (Y : L → G) :
    ∃ c : L → ℝ, Mask Y c ∧
      testMean ρ u v w Y = 𝔼 l, c l * ⟪u, ρ (Y l*w) v⟫ := by
  classical
  let f := fun l => ⟪u, ρ (Y l*w) v⟫
  let c := fun l => if Y l = 1 then (0:ℝ) else if 0 ≤ f l then 1 else -1
  refine ⟨c, ⟨fun l => ?_,fun l h => by simp [c,h]⟩, ?_⟩
  · unfold c; split_ifs <;> norm_num
  · refine expect_congr rfl fun l _ => ?_
    change score ρ u v w (Y l) = c l * f l
    unfold c score
    split_ifs with h h'
    · simp
    · exact (abs_of_nonneg h').trans (one_mul _).symm
    · rw [neg_one_mul]; exact abs_of_neg (lt_of_not_ge h')

theorem mask_test [Fintype L] (ρ : Rep G E) (u v : E) (w : G) {Y : L → G} {c : L → ℝ}
    (hc : Mask Y c) :
    |𝔼 l, c l * ⟪u, ρ (Y l*w) v⟫| ≤ testMean ρ u v w Y := by
  refine (abs_expect_le _ _).trans (expect_le_expect fun l _ => ?_)
  unfold score
  split
  · rename_i h; simp [hc.2 _ h]
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hc.1 _)

open scoped Classical in
def collision (s t y : G) (a : ℝ) : ℝ :=
  if transport s y = transport t y then |a| else 0

/-- Coincident paths pay just one amplitude. Every other pair produces
the next template at the very same slot. -/
theorem cross_bound (ρ : Rep G E) {v : E} (hv : ‖v‖ ≤ 1)
    (w s t y : G) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ⟪a • ρ (s⁻¹*y*w) v, b • ρ (t⁻¹*y*w) v⟫ ≤
      collision s t y a + score ρ v v (nextWord w s t) (nextTest w s t y) := by
  rw [real_inner_smul_left, real_inner_smul_right, action_inner, next_product]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have he := action_bound ρ (nextTest w s t y * nextWord w s t) hv hv
  have hb' := mul_le_of_le_one_left
    (abs_nonneg ⟪v, ρ (nextTest w s t y * nextWord w s t) v⟫) hb
  by_cases h : transport s y = transport t y
  · rw [collision, ite_eq_left h, (next_eq _ _ _ _).mpr h, score_one, add_zero]
    rw [(next_eq w s t y).mpr h] at he hb'
    exact mul_le_of_le_one_right (abs_nonneg _) (hb'.trans he)
  · rw [collision, ite_eq_right h, zero_add, score,
      ite_eq_right (mt (next_eq _ _ _ _).mp h)]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha).trans hb'

end
end Multiplicity

