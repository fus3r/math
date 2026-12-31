import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Uniform real quadratic forms on Cayley graphs. -/
namespace Cayley
open Finset
open scoped BigOperators
noncomputable section

variable {X I : Type*} [Fintype X] [Fintype I]

def pair (f g : X → ℝ) : ℝ := 𝔼 x, f x * g x

def density (S : Finset X) : ℝ := S.card / (Fintype.card X : ℝ)

open scoped Classical in
def ind (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

section
omit [Fintype X]

@[simp] theorem ind_of_mem {S : Finset X} {x : X} (hx : x ∈ S) :
    ind S x = 1 := ite_eq_left hx

@[simp] theorem ind_of_notMem {S : Finset X} {x : X} (hx : x ∉ S) :
    ind S x = 0 := ite_eq_right hx

theorem ind_nonneg (S : Finset X) (x : X) : 0 ≤ ind S x := by
  unfold ind
  split <;> simp

theorem ind_le (S : Finset X) (x : X) : ind S x ≤ 1 := by
  unfold ind
  split <;> simp

@[simp] theorem ind_sq (S : Finset X) (x : X) : ind S x * ind S x = ind S x := by
  unfold ind
  split <;> simp

end

@[simp] theorem mean_ind (S : Finset X) : (𝔼 x, ind S x) = density S := by
  classical
  rw [Fintype.expect_eq_sum_div_card, density]
  simp [ind]

@[simp] theorem pair_ind (S : Finset X) : pair (ind S) (ind S) = density S := by
  simp [pair]

theorem density_nonneg (S : Finset X) : 0 ≤ density S := by
  unfold density
  positivity

theorem mean_sq [Nonempty X] (f : X → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, (f x)^2 := by
  simpa only [mul_one, one_pow, Fintype.expect_const] using
    expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

theorem mean_prod {Y : Type*} [Fintype Y] (f : X × Y → ℝ) :
    (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← univ_product_univ, expect_product]

/-- Every sample is a permutation, hence preserves the uniform law. -/
theorem mean_perm (e : Equiv.Perm X) (f : X → ℝ) : (𝔼 x, f (e x)) = 𝔼 x, f x :=
  Fintype.expect_equiv e _ _ fun _ => rfl

/-- Finite conditional expectation. The third law says that one can average
both arguments of a pairing when the second one is already averaged. -/
structure Resampler (X : Type*) [Fintype X] where
  avg : (X → ℝ) → X → ℝ
  mono : ∀ {f g}, f ≤ g → avg f ≤ avg g
  mean : ∀ f, (𝔼 x, avg f x) = 𝔼 x, f x
  pair_avg : ∀ f g, pair f (avg g) = pair (avg f) (avg g)
  zero : avg 0 = 0
  add : ∀ f g, avg (f + g) = avg f + avg g
  one : avg 1 = 1

/-- Resampling by uniformly chosen permutations. The sole extra condition
is invariance of the average along each orbit. -/
def resample [Nonempty I] (e : I → Equiv.Perm X)
    (inv : ∀ (f : X → ℝ) (x : X) (i : I),
      (𝔼 j, f (e j (e i x))) = 𝔼 j, f (e j x)) : Resampler X where
  avg f x := 𝔼 i, f (e i x)
  mono h x := expect_le_expect fun i _ => h (e i x)
  mean f := by
    rw [expect_comm]
    simp only [mean_perm, Fintype.expect_const]
  pair_avg f g := by
    let h (x : X) := 𝔼 j, g (e j x)
    change (𝔼 x, f x * h x) = 𝔼 x, (𝔼 i, f (e i x)) * h x
    simp_rw [expect_mul]
    rw [expect_comm univ univ (fun x i => f (e i x) * h x)]
    symm
    refine Eq.trans ?_ (Fintype.expect_const (ι := I) (𝔼 x, f x * h x))
    exact expect_congr rfl fun i _ => Fintype.expect_equiv (e i) _ _ fun x => by
      change f (e i x) * h x = f (e i x) * h (e i x)
      rw [show h (e i x) = h x from inv g x i]
  zero := by ext; simp
  add f g := by ext; simp [expect_add_distrib]
  one := by ext; simp

/-- A loop-free family of steps is allowed to list either both orientations
or just one. Independence has the same meaning in both conventions. -/
def Independent (step : I → X → X) (S : Finset X) : Prop :=
  ∀ i x, x ∈ S → step i x ∉ S

def form (step : I → X → X) (f : X → ℝ) : ℝ :=
  𝔼 i, pair f (f ∘ step i)

theorem Independent.vanish {step : I → X → X} {S : Finset X}
    (h : Independent step S) : form step (ind S) = 0 := by
  refine expect_eq_zero fun i _ => expect_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · simp [h i x hx]
  · simp [hx]

end
end Cayley
