import Positioning.FixedCayley.Family
import Positioning.FixedCayley.Count

/-! A path is indexed by the total number of exposed variables, including
the arbitrary deterministic initial weights. -/

namespace FixedCayley
open FixedAudit Filter Topology Finset
noncomputable section
attribute [local instance] FixedAudit.primeFact FixedAudit.primeNZ FixedAudit.completeFD

open scoped InnerProductSpace

variable {E G : Type} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {n s k : ℕ}

theorem form_bound (A : Op E) (x : E) : |form A x| ≤ ‖A‖ * ‖x‖^2 := by
  rw [form, ContinuousLinearMap.reApplyInnerSelf_apply, sq, ← mul_assoc]
  exact (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)))

theorem upper_of_norm {A : Op E} {b : ℝ} (h : ‖A‖ ≤ b) : Upper A b :=
  fun x => (le_abs_self _).trans ((form_bound A x).trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _)))

def increment (a : ℝ) : ℝ := Real.sqrt (1 + 4 * a^2) - 1
theorem increment_nonneg (a : ℝ) : 0 ≤ increment a :=
  sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))

theorem increment_le (a : ℝ) : increment a ≤ 2 * a^2 := by
  rw [increment, sub_le_iff_le_add, Real.sqrt_le_left (by positivity)]
  nlinarith [sq_nonneg (a^2)]

theorem increment_light (hk : 2 ≤ k) {a : ℝ} (ha : |a| = light k) :
    increment a = step k := by
  rw [step_eq hk, ← ha, sq_abs, increment]

abbrev Weights := ℕ → ℝ
def wall (a : Weights) (n : ℕ) : ℝ := 1 + ∑ i ∈ range n, increment (a i)
def mass (a : Weights) (n : ℕ) : ℝ := ∑ i ∈ range n, |a i|

theorem wall_succ (a : Weights) (n : ℕ) : wall a (n+1) = wall a n + increment (a n) := by
  rw [wall, sum_range_succ, wall, add_assoc]

theorem wall_one (a : Weights) (n : ℕ) : 1 ≤ wall a n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => increment_nonneg _)

theorem wall_const (hk : 2 ≤ k) {u : ℝ} (hu : |u| = light k) (n : ℕ) :
    wall (fun _ => u) n = barrier k n := by
  simp only [wall, increment_light hk hu, sum_const, card_range, nsmul_eq_mul, barrier]

structure Path (k s : ℕ) (a : Weights) : Prop where
  length : s ≤ k
  small : mass a s ≤ 1/8
  weights : ∀ i, s ≤ i → |a i| = light k

variable [FiniteDimensional ℂ E] (ρ : Representation ℂ G E)

def letter (g : G) : Op E := op ρ g + star (op ρ g)
def walk (g : Fin n → G) (a : Weights) : Op E :=
  ∑ i : Fin n, a i • letter ρ (g i)

theorem walk_const (g : Fin n → G) (u : ℝ) :
    walk ρ g (fun _ => u) = u • adjacency ρ g := by
  rw [adjacency,smul_sum]; rfl

theorem walk_snoc (g : Fin n → G) (a : Weights) (y : G) :
    walk ρ (Fin.snoc g y) a = walk ρ g a + a n • letter ρ y := by
  simp only [walk, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.snoc_castSucc,
    Fin.val_castSucc, Fin.val_last]

theorem walk_step (g : Fin (n+1) → G) (a : Weights) :
    walk ρ g a = walk ρ (history (Nat.le_succ n) g) a + a n • letter ρ (g (Fin.last n)) :=
  (congrArg (fun z => walk ρ z a) (snoc_history g)).symm.trans (walk_snoc ρ _ _ _)

theorem letter_sa (g : G) : IsSelfAdjoint (letter ρ g) :=
  by simp only [isSelfAdjoint_iff, letter, star_add, star_star, add_comm]

theorem walk_sa (g : Fin n → G) (a : Weights) : IsSelfAdjoint (walk ρ g a) := by
  simp only [isSelfAdjoint_iff, walk, star_sum]
  exact sum_congr rfl fun i _ => (IsSelfAdjoint.all (a i)).smul (letter_sa ρ (g i))

variable {ρ}
theorem norm_op_le (hu : Unitary ρ) (g : G) : ‖op ρ g‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (unitary_norm hu g x).le

theorem letter_norm (hu : Unitary ρ) (g : G) : ‖letter ρ g‖ ≤ 2 := by
  unfold letter
  rw [← inv_eq_adjoint hu]
  exact (norm_add_le _ _).trans ((add_le_add (norm_op_le hu _) (norm_op_le hu _)).trans_eq
    (by norm_num))

theorem walk_norm (hu : Unitary ρ) (g : Fin n → G) (a : Weights) :
    ‖walk ρ g a‖ ≤ mass a n * 2 := by
  rw [walk, mass, ← Fin.sum_univ_eq_sum_range, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (letter_norm hu _) (abs_nonneg _)

theorem Path.initial {a : Weights} (h : Path k s a) (hu : Unitary ρ) (g : Fin s → G) :
    Upper (walk ρ g a) (wall a s) := by
  apply upper_of_norm
  exact (walk_norm hu g a).trans (by linarith [h.small,wall_one a s])

def H (a : Weights) (t : Draw n) (i : Index t.1) :=
  walk (block t.1 i).rep t.2 a

def WalkBound (a : Weights) (n : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ t in draws n, ∀ i, Upper (H a t i) (wall a n + δ)

theorem WalkBound.mono {a : Weights} {δ ε : ℝ} (h : WalkBound a n δ) (he : δ ≤ ε) :
    WalkBound a n ε :=
  Eventually.mono h fun _ ht i => (ht i).mono (add_le_add_right he _)

theorem fixed_of_walk
    (hs : ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, |u| = light k →
        WalkBound (fun _ => u) k (allowance k)) :
    FixedAudit.Target := by
  apply fixed_of_blocks
  filter_upwards [hs, eventually_ge_atTop 2] with k hk h₂ u hu
  filter_upwards [hk u hu] with t ht i
  have hh := ht i
  rw [H, walk_const, wall_const h₂ hu] at hh
  exact hh

end
end FixedCayley
