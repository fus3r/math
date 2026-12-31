import Positioning.Multiplicity.Product

/-!
Tools for splitting the coefficients by slot and resampling the positions
outside a fixed set. Every letter keeps its original probability.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

variable {I X : Type*} {k : ℕ}

theorem avg_sum [Fintype L] (s : Finset I) (f : L → I → E) :
    avg (fun l => ∑ i ∈ s, f l i) = ∑ i ∈ s, avg (fun l => f l i) := by
  simp only [avg, ← smul_sum]
  rw [sum_comm]

theorem avg_zero [Fintype L] : avg (fun _ : L => (0:E)) = 0 := by simp [avg]

theorem avg_bound [Fintype L] [Nonempty L] {f : L → E} {r : ℝ} (h : ∀ l, ‖f l‖ ≤ r) :
    ‖avg f‖ ≤ r := (norm_avg _).trans (expect_bound h)

theorem split_avg [Fintype L] [Fintype X] [DecidableEq X] (g : L → X) (f : L → E) :
    avg f = ∑ x, avg (fun l => if g l = x then f l else 0) := by
  rw [← avg_sum]
  simp

theorem split_mass [Fintype L] [Fintype X] [DecidableEq X] (g : L → X) (w : L → ℝ) :
    ∑ x, (𝔼 l, if g l = x then w l else 0) = 𝔼 l, w l := by
  rw [← expect_sum_comm]
  simp

def blend (R : Finset (Fin k)) (z p : Path I k) : Path I k := fun i =>
  if i ∈ R then z i else p i

theorem resample [Fintype I] [Nonempty I] (R : Finset (Fin k)) (f : Path I k → E) :
    avg f = avg (fun z => avg (fun p => f (blend R z p))) := by
  let swap : Path I k × Path I k → Path I k × Path I k := fun q =>
    ⟨blend R q.1 q.2, blend R q.2 q.1⟩
  have he : Function.Involutive swap := by
    intro q
    ext i <;> simp only [swap, blend] <;> split <;> rfl
  let e := he.toPerm
  have ha := avg_equiv e (fun q => f (blend R q.1 q.2)) (fun q => f q.1) (by intros; rfl)
  rw [avg_prod,avg_prod] at ha
  simpa only [avg_const] using ha.symm

def orbit (ρ : Rep G E) [Fintype L] (Y : L → G) (c : L → ℝ) (x : E) :=
  avg fun l => c l • ρ (Y l) x

theorem orbit_bound (ρ : Rep G E) [Fintype L] (Y : L → G) (c : L → ℝ)
    {x : E} (hx : ‖x‖ ≤ 1) : ‖orbit ρ Y c x‖ ≤ 𝔼 l, |c l| := by
  refine (norm_avg _).trans (expect_le_expect fun l _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_right (abs_nonneg _) hx

namespace Channel
variable (U : Channel G I)

def route (p : Path I k) := join fun i => U.step (p i)

def cost (p : Path I k) := ∏ i, U.amp (p i)

omit [Group G] in
theorem cost_bound (p : Path I k) : |U.cost p| ≤ 1 := by
  rw [cost,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => U.bound _)

def freeze (a : I) : Channel G I := ⟨fun _ => U.step a,fun _ => U.amp a,fun _ => U.bound a⟩

variable [DecidableEq I]

def restrict (s : Finset I) : Channel G I where
  step := U.step
  amp i := if i ∈ s then U.amp i else 0
  bound i := by split; exact U.bound i; simp

def stages (R : Finset (Fin k)) (z : Path I k) (s : Path (Finset I) k) :
    Path (Channel G I) k := fun t =>
  if t ∈ R then U.freeze (z t) else U.restrict (s t)

omit [Group G] in
theorem stages_step (R : Finset (Fin k)) (z p : Path I k) (s : Path (Finset I) k) :
    (fun i => (U.stages R z s i).step (p i)) = fun i => U.step (blend R z p i) := by
  funext i; simp only [stages,blend]; split <;> rfl

omit [Group G] in
theorem stages_amp (R : Finset (Fin k)) (z p : Path I k) (s : Path (Finset I) k) (i : Fin k) :
    (U.stages R z s i).amp (p i) =
      if i ∉ R → p i ∈ s i then U.amp (blend R z p i) else 0 := by
  by_cases h : i ∈ R
  · simp [stages,h,blend,freeze]
  · simp [stages,h,blend,restrict]

omit [Group G] in
theorem stages_cost (R : Finset (Fin k)) (z p : Path I k) (s : Path (Finset I) k) :
    (∏ i, (U.stages R z s i).amp (p i)) =
      if ∀ i ∉ R, p i ∈ s i then U.cost (blend R z p) else 0 := by
  by_cases h : ∀ i ∉ R, p i ∈ s i
  · rw [ite_eq_left h]
    exact prod_congr rfl fun i _ => by rw [stages_amp,ite_eq_left (h i)]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,hu⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [stages_amp,hi,hu])

end Channel

end
end Multiplicity

