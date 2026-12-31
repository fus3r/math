import Positioning.Multiplicity.Blend
import Positioning.Multiplicity.Cross

/-!
Product sets of permitted letters in multiplicity.tex §8. The sets at
free positions may depend on the slot and the fixed letters. The
commuting estimate will be applied after moving each test by its prefix.
-/
namespace Multiplicity
open Finset
open scoped BigOperators RealInnerProductSpace
noncomputable section

variable {E G B J L : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G]

namespace Channel
variable {I : Type*} {k : ℕ} [DecidableEq I] (U : Channel G I)

def initial (p : Path I k) (t : Fin k) := before (fun i => U.step (p i)) t

def Closed (rev : Equiv.Perm I) (s : Finset I) : Prop := ∀ i, rev i ∈ s ↔ i ∈ s

structure Reversal (rev : Equiv.Perm I) : Prop where
  inv : ∀ i, U.amp i ≠ 0 → U.step (rev i) = (U.step i)⁻¹
  equal : ∀ i, U.amp (rev i) = U.amp i

structure Box (rev : Equiv.Perm I) (quiet : G → I → Prop)
    (y : G) (f : Path I k → ℝ) (R : Finset (Fin k)) (z : Path I k) where
  scale : ℝ
  bound : |scale| ≤ 1
  pool : Path (Finset I) k
  value : ∀ p : Path I k, f (blend R z p) = scale * ∏ i, (U.stages R z pool i).amp (p i)
  closed : ∀ t ∉ R, Closed rev (pool t)
  silent : scale ≠ 0 → ∀ t ∉ R, ∀ p : Path I k, Eligible (U.stages R z pool) t p →
    ∀ a ∈ pool t, quiet (transport (U.initial (blend R z p) t) y) a

variable [Fintype L] [Fintype I] (ρ : Rep G E)

def out (Y : L → G) (f : L → Path I k → ℝ) (c : L → ℝ) (x : E) :=
  avg fun l => c l • avg fun p => f l p • ρ ((U.route p)⁻¹ * Y l) x

/-- Power estimate for one inactive alphabet on all relevant prefixes. -/
def Damped (rev : Equiv.Perm I) (quiet : G → I → Prop) (Y : L → G)
    (k n : ℕ) (e : ℝ) : Prop :=
  ∀ (s : Finset I), Closed rev s → ∀ (p : Path I k) (t : Fin k) (c : L → ℝ),
    Mask Y c →
    (∀ l, c l ≠ 0 → ∀ i ∈ s, quiet (transport (U.initial p t) (Y l)) i) →
    ∀ x : E, ‖x‖ ≤ 1 →
      ‖((U.restrict s).op ρ)^[n] (ρ (U.initial p t)⁻¹ (orbit ρ Y c x))‖ ≤ e

omit [Fintype L] in
theorem restrict_sym {rev : Equiv.Perm I} (hr : U.Reversal rev)
    {s : Finset I} (h : Closed rev s) : SymmetricOp ((U.restrict s).op ρ) := by
  apply symmetric _ _ rev
  · intro i hi
    apply hr.inv
    exact fun he => hi (by simp [restrict,he])
  · intro i; simp [restrict,h i,hr.equal]

theorem product_orbit (Y : L → G) (R : Finset (Fin k)) (z : Path I k)
    (s : Path (Finset I) k) (c : L → ℝ) (x : E) :
    product ρ (U.stages R z s) (orbit ρ Y c x) =
      avg (fun l => c l • avg (fun p : Path I k =>
        (∏ i, (U.stages R z s i).amp (p i)) • ρ ((U.route (blend R z p))⁻¹ * Y l) x)) := by
  simp only [product,orbit,action_avg,map_smul,← avg_smul]
  rw [avg_comm]
  refine avg_congr fun l => avg_congr fun p => ?_
  rw [stages_step,action,smul_comm]
  rfl

variable [Nonempty I] {Y : L → G} {rev : Equiv.Perm I} {quiet : G → I → Prop}
    {r σ : ℝ} {m : ℕ} {R : Finset (Fin k)} {z : Path I k}

theorem cell (hr : 0 < r) (hr' : r ≤ 1) (hσ : 0 ≤ σ) (hU : U.Reversal rev)
    (hp : U.Damped ρ rev quiet Y k (2^m) (r^(2^m)*σ))
    {c : L → ℝ} (hc : Mask Y c) {x : E} (hx : ‖x‖ ≤ 1)
    {s : Path (Finset I) k}
    (hs : ∀ t ∉ R, Closed rev (s t))
    (h : ∀ l, c l ≠ 0 → ∀ t ∉ R, ∀ p : Path I k, Eligible (U.stages R z s) t p →
      ∀ a ∈ s t, quiet (transport (U.initial (blend R z p) t) (Y l)) a) :
    ‖product ρ (U.stages R z s) (orbit ρ Y c x)‖ ≤
      r^#Rᶜ * (𝔼 l, |c l|) + k * σ := by
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left
    (orbit_bound ρ Y c hx) (pow_nonneg hr.le #Rᶜ)) _)
  apply contract_product ρ _ Rᶜ _ hr hr' hσ _ (m := m)
  · intro t ht p he
    have ht' := mem_compl.mp ht
    rw [U.stages_step]
    have hu : U.stages R z s t = U.restrict (s t) := ite_eq_right ht'
    rw [hu]
    exact hp _ (hs _ ht') _ t c hc (fun l hl => h l hl _ ht' p he) _ hx
  · intro t ht
    have ht' := mem_compl.mp ht
    simp only [stages,ite_eq_right ht']
    apply U.restrict_sym ρ hU (hs _ ht')

end Channel

end
end Multiplicity

